import PairModelTriple
import BatchCore
import Mathlib.Logic.Equiv.Fin.Basic
import PairModelLayout

-- Begin PairModelUntouched.lean

/-! Last marked-triple block. The weight of an incident edge among all 55
is 18/55, and its moment is the two endpoint orders times nine sites divided
by 18. The removed edge itself has weight 1/55, leaving 36 undirected pairs. -/
namespace Thomson.PairModel
open Finset Thomson.Sem Thomson.DualCert
noncomputable section
set_option maxHeartbeats 900000

theorem rebase {i j : Site} (hij : i ≠ j) (f : Site → ℝ) :
    (∑ k, f k) = f i + f j + ∑ k ∈ sites i j, f k := by
  have h : sites i j = ((univ : Finset Site).erase i).erase j := by
    ext k
    simp [sites,ne_comm,and_comm]
  rw [h,add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ i)]

theorem orient_edges (f : Site → Site → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ a, ∑ b, if a ≠ b then f a b else 0) =
      2 * ∑ e ∈ edges, f e.1 e.2 := by
  rw [edges,sum_filter,Fintype.sum_prod_type,two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hl|he|hg
  · simp [hl,hl.ne,not_lt.mpr hl.le]
  · simp [he]
  · simp [hg,hg.ne',not_lt.mpr hg.le,hf i j]

def untouched (i j : Site) : Finset Edge :=
  (sites i j ×ˢ sites i j).filter (fun e => e.1 ≠ e.2)

theorem untouched_identity {i j : Site} (hij : i ≠ j)
    (f : Site → Site → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ e ∈ edges, f e.1 e.2) / 55 - f i j / 55 -
       (18/55)*((∑ k ∈ sites i j, (f i k + f j k))/18) =
       (∑ e ∈ untouched i j, f e.1 e.2)/110 := by
  let D := fun x y => if x ≠ y then f x y else 0
  have hi : ∀ k ∈ sites i j, D i k = f i k := fun k h => if_pos (mem_filter.mp h).2.1
  have hj : ∀ k ∈ sites i j, D j k = f j k := fun k h => if_pos (mem_filter.mp h).2.2
  have e1 : ∀ k ∈ sites i j, D k i = f i k := by
    intro k h
    rw [← hi k h]
    simp only [D,ne_comm,hf k i]
  have e2 : ∀ k ∈ sites i j, D k j = f j k := by
    intro k h
    rw [← hj k h]
    simp only [D,ne_comm,hf k j]
  have h := orient_edges f hf
  change (∑ x, ∑ y, D x y) = _ at h
  have t : (∑ x ∈ sites i j, ∑ y, D x y) =
      (∑ x ∈ sites i j, f i x) + (∑ x ∈ sites i j, f j x) +
      ∑ x ∈ sites i j, ∑ y ∈ sites i j, D x y := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [rebase hij (D k), e1 k hk,e2 k hk]
  rw [rebase hij (fun x => ∑ y, D x y), rebase hij (D i), rebase hij (D j),
      sum_congr rfl hi, sum_congr rfl hj,t] at h
  have h1 : D i i = 0 := if_neg (not_not.mpr rfl)
  have h2 : D j j = 0 := if_neg (not_not.mpr rfl)
  have h3 : D i j = f i j := if_pos hij
  have h4 : D j i = f i j := (if_pos (Ne.symm hij)).trans (hf j i)
  rw [h1,h2,h3,h4] at h
  rw [sum_add_distrib,untouched,sum_filter,sum_product]
  change _ = (∑ x ∈ sites i j, ∑ y ∈ sites i j, D x y)/110
  linarith only [h]

theorem untouched_count {i j : Site} (hij : i ≠ j) : (untouched i j).card = 72 := by
  have h := untouched_identity hij (fun _ _ => 1) (fun _ _ => rfl)
  have hcard := removed_count hij
  rw [removed,card_image_of_injOn (inj_place hij),source,card_product] at hcard
  simp only [card_univ,Fintype.card_fin] at hcard
  have h9 : (sites i j).card = 9 := by omega
  simp only [sum_const,nsmul_eq_mul,edge_count,h9] at h
  have hu : ((untouched i j).card:ℝ) = 72 := by linarith
  exact_mod_cast hu

theorem untouched_psd {i j : Site} (p : Configuration 11) (n : ℕ) :
    PSDn (mat (untouched i j) (fun _ => 1 / 110)
      (fun k e => cheb k (dt p e))) n :=
  mat_psd _ _ _ _ (fun _ _ => by norm_num)

end
end Thomson.PairModel
#print axioms Thomson.PairModel.untouched_identity
#print axioms Thomson.PairModel.untouched_count
#print axioms Thomson.PairModel.untouched_psd

-- Begin PairModelMarginals.lean

/-! Exact marginals of the configuration moment coordinates.  A missing
vertex in an order-k monomial reduces to the order-(k-1) orbit without
a change in its normalized expectation.  The dual use of ordered pairs
and unordered edges is handled by the second identity. -/
namespace Thomson.PairModel
open Finset Thomson.CapHigh
noncomputable section
set_option maxHeartbeats 1200000

def tailSites {k : ℕ} (u : Inj (k+1)) : Inj k :=
  (Equiv.embeddingFinSucc k Site u).1

theorem orbit_tail {k : ℕ} (hk : k < 11) (F : Inj k → ℝ) :
    orbit (fun u : Inj (k+1) => F (tailSites u)) = orbit F := by
  classical
  let out (u : Inj k) := {i : Site // i ∉ Set.range u}
  have hc (u : Inj k) : Fintype.card (out u) = 11-k := by
    change Fintype.card (↥(Set.range u)ᶜ : Type) = 11-k
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  have hs : (∑ u : Inj (k+1), F (tailSites u)) =
      ((11-k:ℕ):ℝ) * ∑ u : Inj k, F u := by
    calc
      _ = ∑ x : (Σ u : Inj k, out u), F x.1 :=
        Equiv.sum_comp (Equiv.embeddingFinSucc k Site) (fun x => F x.1)
      _ = _ := by simp only [Fintype.sum_sigma,sum_const,card_univ,nsmul_eq_mul,hc,mul_sum]
  have hcard : Fintype.card (Inj (k+1)) = (11-k)*Fintype.card (Inj k) := by
    simp only [Fintype.card_embedding_eq,Fintype.card_fin,Nat.descFactorial_succ]
  have hd : (0 : ℝ) < ((11-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [orbit,orbit,hs,hcard,Nat.cast_mul,mul_div_mul_left _ _ hd.ne']

def duo : Finset Edge := univ.filter fun e => e.1 ≠ e.2

def asPair : Inj 2 ≃ duo where
  toFun u := ⟨(u 0,u 1),mem_filter.mpr ⟨mem_univ _,u.injective.ne (by decide : (0:Fin 2) ≠ 1)⟩⟩
  invFun e := ⟨![e.val.1,e.val.2],by
    have h := (mem_filter.mp e.property).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h,Ne.symm h]⟩
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv e := by rfl

def asTriple : Inj 3 ≃ triples where
  toFun u := ⟨(u 0,u 1,u 2),mem_filter.mpr ⟨mem_univ _,
    u.injective.ne (by decide : (0:Fin 3) ≠ 1),
    u.injective.ne (by decide : (0:Fin 3) ≠ 2),
    u.injective.ne (by decide : (1:Fin 3) ≠ 2)⟩⟩
  invFun t := ⟨![t.val.1,t.val.2.1,t.val.2.2],by
    have ⟨hi,hj,hk⟩ := (mem_filter.mp t.property).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hi,hj,hk,Ne.symm hi,Ne.symm hj,Ne.symm hk]⟩
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv t := by rfl

theorem two_average (F : Site → Site → ℝ) (h : ∀ i j, F i j = F j i) :
    orbit (fun u : Inj 2 => F (u 0) (u 1)) = (∑ e ∈ edges, F e.1 e.2) / 55 := by
  have he : (∑ u : Inj 2, F (u 0) (u 1)) = 2 * ∑ e ∈ edges, F e.1 e.2 := by
    calc
      _ = ∑ t : duo, F t.val.1 t.val.2 :=
        Equiv.sum_comp asPair (fun t => F t.val.1 t.val.2)
      _ = ∑ t ∈ duo, F t.1 t.2 := sum_attach duo (fun t => F t.1 t.2)
      _ = _ := by rw [duo,sum_filter,Fintype.sum_prod_type]; exact orient_edges F h
  rw [orbit,he,moment_sizes.2.2.1]
  norm_num
  <;> ring

theorem three_average (F : T3 → ℝ) :
    orbit (fun u : Inj 3 => F (u 0,u 1,u 2)) = (∑ t ∈ triples, F t) / 990 := by
  have he : (∑ u : Inj 3, F (u 0,u 1,u 2)) = ∑ t ∈ triples, F t := by
    calc
      _ = ∑ t : triples, F t.val := Equiv.sum_comp asTriple (fun t => F t.val)
      _ = _ := sum_attach triples F
  rw [orbit,he,moment_sizes.2.2.2.1]
  norm_num

theorem power_two (p : Configuration 11) (k : ℕ) :
    coordinate (k:=2) p [(0,1,k)] = (∑ e ∈ edges, dt p e ^ k) / 55 := by
  simp only [coordinate,onSites,mul_one]
  exact two_average (fun i j => dt p (i,j)^k) fun i j =>
    congrArg (fun x : ℝ => x^k) (dot_comm (p i) (p j))

end
end Thomson.PairModel
#print axioms Thomson.PairModel.orbit_tail
#print axioms Thomson.PairModel.two_average
#print axioms Thomson.PairModel.three_average

-- Begin PairModelModes.lean

/-! The actual mode order of the unconditional physical pencils. D16 and D14
use the same orbit representatives at each degree. D12 has been projected
to one constant plus 599 triple coordinates and 901 four-site orbits. -/
namespace Thomson.PairModel
open Finset Layout Thomson.FixedRows.Unconditional
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

def avgMode {α : Type} [Fintype α] (f : α → Mon) : Mode :=
  Mode.average (Fintype.card α) fun i => f ((Fintype.equivFin α).symm i)

theorem avgMode_eval {α : Type} [Fintype α] (f : α → Mon)
    (w : Window) (p : Configuration 11) (e : Edge) :
    Mode.eval w p e (avgMode f) = (∑ i : α, evalMon p (f i)) / Fintype.card α := by
  rw [avgMode,Mode.eval]
  exact congrArg (fun a : ℝ => a / Fintype.card α)
    (Equiv.sum_comp (Fintype.equivFin α).symm fun i => evalMon p (f i))

def powered {k : ℕ} (u : Inj k) : List (Factor k) → Mon
  | [] => []
  | (i,j,r)::xs => List.replicate r ((u i,u j),1) ++ powered u xs

theorem replicate_eval (p : Configuration 11) (e : Edge) (r : ℕ) (xs : Mon) :
    evalMon p (List.replicate r (e,1) ++ xs) = dt p e ^ r * evalMon p xs := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,evalMon,ih,pow_succ']
    change dt p e * _ = _
    ring

theorem powered_eval {k : ℕ} (p : Configuration 11) (u : Inj k) (xs : List (Factor k)) :
    evalMon p (powered u xs) = onSites p u xs := by
  induction xs with
  | nil => rfl
  | cons a b ih =>
    obtain ⟨i,j,r⟩ := a
    rw [powered,replicate_eval,ih,onSites]

def rawOrbit {k : ℕ} (xs : List (Factor k)) : Mode :=
  avgMode (fun u : Inj k => powered u xs)

theorem rawOrbit_eval {k : ℕ} (p : Configuration 11) (w : Window) (e : Edge)
    (xs : List (Factor k)) :
    Mode.eval w p e (rawOrbit xs) = coordinate p xs := by
  rw [rawOrbit,avgMode_eval]
  simp only [coordinate,orbit,powered_eval]

def orbit2Mode (x : ℕ) :=
  rawOrbit (k:=2) [(0,1,x)]

def orbit3Mode (i : ℕ) :=
  let x := atSlot orbit3 i
  rawOrbit (k:=3) [(0,1,x 0),(0,2,x 1),(1,2,x 2)]

def orbit4Mode (tab : List ℕ) (i : ℕ) :=
  let x := atSlot tab i
  rawOrbit (k:=4) [(0,1,x 0),(0,2,x 1),(0,3,x 2),(1,2,x 3),(1,3,x 4),(2,3,x 5)]

def d16Mode (_e : Edge) (i : ℕ) : Mode :=
  if i = 0 then .zero
  else if i ≤ 17 then orbit2Mode (i-1)
  else if i ≤ 221 then orbit3Mode (i-18)
  else if i ≤ 3900 then orbit4Mode orbit4 (i-222)
  else if i ≤ 3934 then .recip (3934-i)
  else .zero

def d14Mode (_e : Edge) (i : ℕ) : Mode :=
  if i = 0 then .zero
  else if i ≤ 15 then orbit2Mode (i-1)
  else if i ≤ 162 then orbit3Mode (i-16)
  else if i ≤ 2147 then orbit4Mode orbit4 (i-163)
  else if i ≤ 2177 then .recip (2177-i)
  else .zero

def t24Global (i : ℕ) : Mode :=
  if i = 0 then .zero
  else if i ≤ 550 then
    let x := atSlot triple24 (i-1)
    avgMode (fun u : Inj 3 =>
      [((u 0,u 1),x 0),((u 0,u 2),x 1),((u 1,u 2),x 2)])
  else if i = 551 then .recip 0
  else if i ≤ 599 then .recip (i-550)
  else .zero

def t24Mode (e : Edge) (i : ℕ) : Mode :=
  if i ≤ 599 then t24Global i
  else if i ≤ 648 then .marked (i-599)
  else if i ≤ 665 then
    let x := atSlot marked24 (i-649)
    avgMode (fun u : (sites e.1 e.2) × Bool =>
      let a := if u.2 then e.2 else e.1
      let b := if u.2 then e.1 else e.2
      [((a,b),x 0),((a,u.1.val),x 1),((b,u.1.val),x 2)])
  else .zero

def d12Mode (_e : Edge) (i : ℕ) : Mode :=
  if i = 0 then .zero
  else if i = 1 then .average 1 (fun _ => [])
  else if i ≤ 600 then t24Global (i-1)
  else if i ≤ 1501 then orbit4Mode extra12 (i-601)
  else .zero

def printedL1 (_e : Edge) (_i : ℕ) : Mode := .negOne

def Frozen (w : Window) (bill : Invoice) (first second : Edge → ℕ → Mode) : Prop :=
  ∃ tests, Replay w bill ⟨first,second,tests⟩

theorem Frozen.valid {w : Window} {bill : Invoice} {a b : Edge → ℕ → Mode}
    (h : Frozen w bill a b) : Valid w bill := by
  obtain ⟨t,ht⟩ := h
  exact ⟨⟨a,b,t⟩,ht⟩

theorem from_fixed_rows
    (r7 : Frozen w7 bill7 d16Mode t24Mode)
    (r8 : Frozen w8 bill8 d14Mode t24Mode)
    (r9 : Frozen w9 bill9 d14Mode t24Mode)
    (r10 : Frozen w10 bill10 d12Mode printedL1)
    (r11 : Frozen w11 bill11 d12Mode printedL1)
    (r12 : Frozen w12 bill12 d12Mode printedL1) : Contractions :=
  ⟨r7.valid,r8.valid,r9.valid,r10.valid,r11.valid,r12.valid⟩

end
end Thomson.PairModel
#print axioms Thomson.PairModel.rawOrbit_eval
#print axioms Thomson.PairModel.from_fixed_rows

-- Begin PairModelLocal.lean

/-! Physical localizer blocks for both D12, D14 and D16 and the shared
T24 chord rows. Young-basis columns are arbitrary linear combinations:
no independence, rational orthogonality or exact spectral gap is used. -/
namespace Thomson.PairModel
open Finset Thomson.Sem Thomson.DualCert
noncomputable section
set_option maxHeartbeats 1050000

/-- Columns of the integer reduction before averaging. -/
abbrev Column (n : ℕ) := List (ℤ × List (Factor n))

def colEval {n : ℕ} (p : Configuration 11) (u : Inj n) (a : Column n) : ℝ :=
  (a.map fun v => (v.1:ℝ)*onSites p u v.2).sum

inductive Minor (n : ℕ) where
  | unit
  | pair (a b : Fin n)
  | triple (a b c : Fin n)

def Minor.eval {n : ℕ} (p : Configuration 11) (u : Inj n) : Minor n → ℝ
  | .unit => 1
  | .pair a b => 1 - dt p (u a,u b)^2
  | .triple a b c => gram p (u a,u b,u c)

theorem Minor.pos {n : ℕ} {p : Configuration 11} (hs : OnUnitSphere p)
    (u : Inj n) (m : Minor n) : 0 ≤ Minor.eval p u m := by
  cases m with
  | unit => norm_num [Minor.eval]
  | pair a b =>
    have h : -1 ≤ dt p (u a,u b) ∧ dt p (u a,u b) ≤ 1 := dot_bounds (hs _) (hs _)
    rw [Minor.eval]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  | triple a b c => exact physical_gram hs _

def localEntry {n : ℕ} (p : Configuration 11) (m : Minor n) (c : ℕ → Column n)
    (i j : ℕ) : ℝ :=
  orbit fun u : Inj n => m.eval p u * colEval p u (c i) * colEval p u (c j)

theorem local_psd {n : ℕ} {p : Configuration 11} (hs : OnUnitSphere p)
    (m : Minor n) (c : ℕ → Column n) (r : ℕ) : PSDn (localEntry p m c) r := by
  have he : localEntry p m c = mat univ
      (fun u : Inj n => m.eval p u / Fintype.card (Inj n))
      (fun i u => colEval p u (c i)) := by
    funext i j
    rw [localEntry,orbit,sum_div,mat]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact mat_psd _ _ _ _ fun u _ => div_nonneg (m.pos hs u) (by positivity)

def lift1 (base : CS1) : ℕ → CS1
  | 0 => chord 1 1
  | k+1 => nrm1 (mul1 base (lift1 base k))

def powerChord (k : ℕ) : CS1 := lift1 (polar 1 1) k

theorem powerChord_eval (k : ℕ) (z : ℝ) :
    ev1 (powerChord k) z = (1+z)*(1-(1+z)^2/2)^k := by
  unfold powerChord
  induction k with
  | zero => rw [lift1,chord_eval]; push_cast; ring
  | succ k ih =>
    rw [lift1,ev1_nrm1,ev1_mul,polar_eval,ih]
    push_cast
    ring

theorem power_marginal {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (k : ℕ) :
    applySeries (nu p) (powerChord k) = (∑ e ∈ edges, dt p e ^ k)/55 := by
  rw [apply_nu]
  refine congrArg (fun x : ℝ => x/55) (sum_congr rfl fun e he => ?_)
  rw [powerChord_eval,show 1+(d p e - 1) = d p e by ring,d_sq hs,div_eq_iff (d_pos hc he).ne',
    show 1-(2-2*dt p e)/2 = dt p e by ring,mul_comm]

def chordMatrix (p : Configuration 11) (q : CS1) (i j : ℕ) : ℝ :=
  applySeries (nu p) (mul1 q (mul1 [(i,1)] [(j,1)]))

theorem chord_matrix_psd {p : Configuration 11} {q : CS1}
    (hq : ∀ e ∈ edges, 0 ≤ ev1 q (d p e - 1)) (r : ℕ) :
    PSDn (chordMatrix p q) r := by
  have he : chordMatrix p q = mat edges
      (fun e => ev1 q (d p e - 1)/(55*d p e)) (fun i e => cheb i (d p e-1)) := by
    funext i j
    rw [chordMatrix,apply_nu,sum_div,mat]
    refine sum_congr rfl fun e he => ?_
    rw [ev1_mul,ev1_mul]
    simp only [ev1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Rat.cast_one,one_mul]
    rw [div_div]
    ring
  rw [he]
  apply mat_psd
  intro e he
  have hn : 0 ≤ d p e := Real.sqrt_nonneg _
  exact div_nonneg (hq e he) (by positivity)

theorem both_chord_psd {p : Configuration 11} (hs : OnUnitSphere p) (r : ℕ) :
    PSDn (chordMatrix p (chord 1 1)) r ∧ PSDn (chordMatrix p (chord 1 (-1))) r := by
  constructor
  · apply chord_matrix_psd
    intro e _
    rw [chord_eval]
    have hn : 0 ≤ d p e := Real.sqrt_nonneg _
    push_cast
    linarith
  · apply chord_matrix_psd
    intro e _
    rw [chord_eval]
    push_cast
    linarith [d_le hs e]

end
end Thomson.PairModel
#print axioms Thomson.PairModel.local_psd
#print axioms Thomson.PairModel.power_marginal
#print axioms Thomson.PairModel.both_chord_psd
