import BatchWords
import Mathlib.Algebra.BigOperators.Fin
import PrismBudgetInt
import EarlyJetPrice74
import Mathlib.Tactic.NormNum
import ParitySecant

-- PrismCharacter
namespace Thomson.Prism.Route
open Finset
noncomputable section
set_option maxHeartbeats 1700000

/-- Two real signs, encoded as the four characters. -/
def bits (s : Fin 4) (a b : ℕ) : ℕ :=
  (s.val%2)*a + (s.val/2)*b
def χ (s : Fin 4) (j : Letter) : ℤ := (-1)^bits s (fst j.val) (snd j.val)

section
variable {K : Type} [CommRing K]
def alt (s : Fin 4) (x : Letter → K) (j : Letter) := (χ s j:K)*x j

theorem parity (a : ℕ) : (-1:K)^a = (-1:K)^(a%2) := by
  have h := pow_add (-1:K) (a%2) (2*(a/2))
  rw [Nat.mod_add_div,pow_mul] at h
  simpa using h

theorem ortho (a b : ℕ) :
    (∑ s : Fin 4, (-1:K)^(bits s a b)) =
    if a % 2 = 0 ∧ b % 2 = 0 then 4 else 0 := by
  rw [Fin.sum_univ_four]
  simp only [bits]
  norm_num
  rw [pow_add,parity a,parity b]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha|ha <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb|hb <;>
    simp [ha,hb] <;> ring

theorem weighted (x : Letter → K) (s : Fin 4) (v : Word) :
    atWord (alt s x) v = (-1:K)^(bits s (ev v fst) (ev v snd))*atWord x v := by
  induction v with
  | nil => simp [atWord,bits,ev]
  | cons j v ih =>
    have step : bits s (ev (j::v) fst) (ev (j::v) snd) =
        bits s (fst j.val) (snd j.val) + bits s (ev v fst) (ev v snd) := by
      simp [bits,ev]; ring
    rw [step,pow_add]
    simp only [atWord,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih,alt,χ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    ring

theorem observe (x : Letter → K) (l : Poly) :
    4*evl x (part l) = ∑ s, evl (alt s x) l := by
  induction l with
  | nil => simp [evl,weigh,part]
  | cons v l ih =>
    obtain ⟨w,c⟩ := v
    have hf : evl x (part ((w,c)::l)) =
        (if ev w fst % 2 = 0 ∧ ev w snd % 2 = 0 then (c:K)*atWord x w else 0) + evl x (part l) := by
      by_cases hh : ev w fst%2 = 0 ∧ ev w snd%2 = 0 <;> simp [evl,part,hh,weigh]
    rw [hf,mul_add,ih]
    have h1 (s : Fin 4) : evl (alt s x) ((w,c)::l) =
        c*atWord (alt s x) w + evl (alt s x) l := rfl
    simp_rw [h1,weighted]
    rw [sum_add_distrib,← mul_sum,← sum_mul,ortho]
    split <;> ring
end

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.observe

-- PrismTarget

/-! One dyadic polynomial price in a uniformly scaled 19-dimensional ball.
The basis consists of raw monomials. Multinomial weights are already in the
proposed factors, so verification needs no square roots. -/
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2600000

def pluck (u : Fin 19 → ℝ) : Letter → ℝ := Fin.cases (1:ℝ) u
@[simp] theorem pluck0 (u : Fin 19 → ℝ) : pluck u 0 = 1 := rfl
@[simp] theorem pluckS (u : Fin 19 → ℝ) (i : Fin 19) : pluck u i.succ = u i := rfl

def variableAt (i : Fin 19) : Poly := [([i.succ],1)]
def sumP {α : Type} (f : α → Poly) (l : List α) := l.flatMap f
def linear (p : Local) (i : Fin 4) :=
  sumP (fun j => amplify (p.coeff i j) (variableAt j)) (List.finRange 19)
def monomial (p : Local) (t : Term) :=
  mul (mul (mul (pw (linear p 0) t.a) (pw (linear p 1) t.b)) (pw (linear p 2) t.c))
    (pw (linear p 3) t.d)
def offer (p : Local) (t : Term) : Poly :=
  if 2 ≤ t.deg ∧ t.deg ≤ 6 then amplify (t.q * relative t.deg) (monomial p t)
  else []
def totalP (data : Fin 55 → Local) :=
  sumP (fun n => sumP (offer (data n)) (data n).terms) (List.finRange 55)
def radial :=
  sumP (fun j => pw (variableAt j) 2) (List.finRange 19)

section
variable {K : Type} [CommRing K] (x : Letter → K)
theorem sumP_eval {α : Type} (f : α → Poly) (l : List α) :
    evl x (sumP f l) = (l.map fun z => evl x (f z)).sum := by
  induction l with
  | nil => simp [sumP,evl,weigh]
  | cons a l ih =>
    unfold sumP at *
    rw [List.flatMap_cons,plus,ih,List.map_cons,List.sum_cons]

theorem finP_eval {n : ℕ} (f : Fin n → Poly) :
    evl x (sumP f (List.finRange n)) = ∑ j, evl x (f j) := by
  rw [sumP_eval,List.finRange,List.map_ofFn,List.sum_ofFn] <;> rfl
theorem variable_eval (j : Fin 19) : evl x (variableAt j) = x j.succ := by
  simp [evl,variableAt,weigh,atWord]
theorem linear_eval (p : Local) (i : Fin 4) :
    evl x (linear p i) = ∑ j, (p.coeff i j:K) * x j.succ := by
  simp only [linear,finP_eval,scalar_ev,variable_eval]
theorem monomial_eval (p : Local) (t : Term) :
    evl x (monomial p t) = (evl x (linear p 0))^t.a * (evl x (linear p 1))^t.b *
      (evl x (linear p 2))^t.c * (evl x (linear p 3))^t.d := by
  simp only [monomial,times_ev,powers]
theorem radial_eval : evl x radial = ∑ j : Fin 19, x j.succ ^ 2 := by
  simp only [radial,finP_eval,powers,variable_eval]
end

theorem linear_real (u : Dir) (p : Local) (i : Fin 4) :
    evl (pluck u) (linear p i) = B * p.y u i := by
  simp only [linear_eval,pluckS,Local.y,mul_sum]
  exact sum_congr rfl fun j _ => by have := posB; field_simp

theorem offer_real (u : Dir) (p : Local) (t : Term) :
    evl (pluck u) (offer p t) = C * (t.level (p.y u) 2 + (8/25)*t.level (p.y u) 3 +
      (8/25)^2 * t.level (p.y u) 4 + (8/25)^3 * t.level (p.y u) 5 +
      (8/25)^4 * t.level (p.y u) 6) := by
  have hp : evl (pluck u) (monomial p t) = (B:ℝ)^t.deg*t.monomial (p.y u) := by
    simp only [monomial_eval,linear_real,mul_pow,Term.deg,pow_add,Term.monomial]
    ring
  rw [offer]
  by_cases h : 2 ≤ t.deg ∧ t.deg ≤ 6
  · rw [if_pos h,scalar_ev,hp]
    have h' : t.deg=2 ∨ t.deg=3 ∨ t.deg=4 ∨ t.deg=5 ∨ t.deg=6 := by omega
    rcases h' with h'|h'|h'|h'|h' <;>
      norm_num [relative,C,B,Term.level,Term.eval,h'] <;> ring
  · have hh : ∀ i, 2 ≤ i → i ≤ 6 → t.deg ≠ i := by omega
    rw [if_neg h]
    simp [evl,weigh,Term.level,hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),
      hh 4 (by decide) (by decide),hh 5 (by decide) (by decide),hh 6 (by decide) (by decide)]

theorem offers_real (u : Dir) (p : Local) (ts : List Term) :
    evl (pluck u) (sumP (offer p) ts) =
    C * Thomson.EarlyJet.Blossom.normalized (fun k => (ts.map fun t => t.level (p.y u) k).sum) (8/25) := by
  induction ts with
  | nil => simp [evl,weigh,sumP,Thomson.EarlyJet.Blossom.normalized]
  | cons t ts ih =>
    unfold sumP at *
    rw [List.flatMap_cons,plus,offer_real,ih]
    simp only [Thomson.EarlyJet.Blossom.normalized,List.map_cons,List.sum_cons]
    ring

theorem total_real (u : Dir) (data : Fin 55 → Local) :
    evl (pluck u) (totalP data) = C * Thomson.EarlyJet.Blossom.normalized (c data u) (8/25) := by
  simp only [totalP,finP_eval,offers_real,Thomson.EarlyJet.Blossom.normalized,c,Local.level,
    mul_add,mul_sum,sum_add_distrib]

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.total_real

-- PrismGram
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
noncomputable section
set_option maxHeartbeats 2400000

structure Bars where
  cubic : List Poly
  quadratic : List Poly

def sqsum (l : List Poly) := sumP (fun p => mul p p) l
def lift (bars : Bars) :=
  sqsum bars.cubic ++ sqsum bars.quadratic ++ amplify (-1) (mul radial (sqsum bars.quadratic))
def budget (data : Fin 55 → Local) (bars : Bars) :=
  totalP data ++ (amplify (-d2) radial ++ amplify d4 (mul radial radial)) ++
    amplify (-factor) (lift bars)
def discrepancy (data : Fin 55 → Local) (bars : Bars) := part (budget data bars)

theorem s_value (x : Letter → ℝ) (l : List Poly) :
    0 ≤ evl x (sqsum l) := by
  induction l with
  | nil => simp [sqsum,sumP,evl,weigh]
  | cons z l ih =>
    change 0 ≤ evl x (mul z z ++ sqsum l)
    rw [plus,times_ev]
    exact add_nonneg (mul_self_nonneg _) ih

theorem lift_nonneg {x : Letter → ℝ} (hx : evl x radial ≤ 1) (b : Bars) :
    0 ≤ evl x (lift b) := by
  simp only [lift,plus,scalar_ev,times_ev,Int.cast_neg,Int.cast_one]
  have h := mul_nonneg (sub_nonneg.mpr hx) (s_value x b.quadratic)
  linarith only [h,s_value x b.cubic]

theorem cp : (0:ℝ) < C := by norm_num [C,B]
theorem fp : (0:ℝ) ≤ factor := by
  have : 0 ≤ factor := by decide +kernel
  exact_mod_cast this

theorem priced (data : Fin 55 → Local) (bars : Bars) (u : Dir)
    (hu : evl (pluck u) radial ≤ 1) :
    evl (pluck u) (budget data bars) ≤
    C * (Blossom.normalized (c data u) (8/25) -
      charge (11/50) (8/25) (139/10^6) (evl (pluck u) radial) - (evl (pluck u) radial)/2^15) := by
  have hz := mul_nonneg fp (lift_nonneg hu bars)
  simp only [budget,plus,scalar_ev,times_ev,total_real,Int.cast_neg]
  rw [neg_mul (factor:ℝ)]
  apply le_trans (add_le_of_nonpos_right (neg_nonpos.mpr hz))
  generalize evl (pluck u) radial = z
  generalize Blossom.normalized (c data u) (8/25) = v
  apply le_of_eq
  rw [show d2 = 6408515602136108394270873989799406521959762854554116099289504204686270277528235024580608000000 by decide +kernel,
    show d4 = 4320495616310021453724883280775506048372712810051958295264030799259323130296383699943424000000 by decide +kernel]
  norm_num [C,B,charge]
  <;> ring

def toll : ℕ := 3*(23557*(2^278*(2^8-1)))
theorem gap {q : ℝ} (h : (11/16:ℝ)^2 ≤ q) : (toll:ℝ) < C * (q/2^15) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 2^15 by norm_num)) cp.le)
  rw [show toll = 8752260021758386822148017391591712671522002774819176696782160719051954177158252223130501120 by decide +kernel]
  norm_num [C,B]

theorem price_general {x : Letter → ℝ} {d : Fin 55 → Local} {bars : Bars}
    {q : ℝ} (hl : (11/16:ℝ)^2 ≤ q) (hu : q ≤ 1)
    (ha : |evl x (discrepancy d bars)| ≤ (toll:ℝ)) (u : Fin 4 → Dir)
    (hv : ∀ s, alt s x = pluck (u s))
    (hq : ∀ s, evl (pluck (u s)) radial = q) :
    4 * charge (11/50) (8/25) (139/10^6) q <
      ∑ s, Blossom.normalized (c d (u s)) (8/25) := by
  have he (s : Fin 4) : evl (alt s x) (budget d bars) ≤
      C * (Blossom.normalized (c d (u s)) (8/25) -
      charge (11/50) (8/25) (139/10^6) q - q/2^15) := by
    rw [hv]
    simpa only [hq s] using priced d bars (u s) ((hq s).trans_le hu)
  have h₁ := sum_le_sum (s:=univ) (fun s _ => he s)
  rw [← observe] at h₁
  have h₂ := (abs_le.mp ha).1
  unfold discrepancy at h₂
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at h₁
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  apply lt_of_mul_lt_mul_left _ cp.le
  linarith only [h₁,h₂,gap hl]
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.price_general
