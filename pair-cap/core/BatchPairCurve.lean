import BatchPairSolid
import BatchPairTests
import PairModelCurveRaw
import PairModelCurveWeights

-- Begin PairModelCurveSound.lean

/-! A single proof of the signed curve expansion for all T24 Legendre
prices.  The pivot is physical and never imposed on a free cube. -/
namespace Thomson.Radix.Curve
open Thomson.PairModel Thomson.Sem Finset
noncomputable section
set_option maxHeartbeats 1600000

def trig (z : ℝ) (k : ℕ) := cheb k z

theorem products_eval (z : ℝ) (i j : ℕ) :
    value (trig z) (products i j) = 2 * trig z i * trig z j := by
  simp only [products,value,Int.cast_one,trig,one_mul,add_zero]
  rw [mul_assoc,cheb_prod]
  unfold Thomson.Sem.dist
  ring

theorem step_eval (z : ℝ) (v : Vec) :
    value (trig z) (step v) = 8 * (1-(1+z)^2/2) * value (trig z) v := by
  induction v with
  | nil => simp [step,value]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    unfold step at ih ⊢
    rw [List.flatMap_cons,value_append,ih]
    simp only [value_append,value_scale,products_eval,value,Int.cast_mul,
      Int.cast_neg,Int.cast_ofNat]
    rw [show trig z 0 = 1 by rfl,show trig z 1 = z by rfl,
        show trig z 2 = 2*z*z-1 by rfl]
    ring

theorem powers_eval (z : ℝ) (n : ℕ) (h : n ≤ 24) :
    value (trig z) (powers n) = 8^n * (1+z) * (1-(1+z)^2/2)^n := by
  induction n with
  | zero => simp [initial,value,trig,cheb]
  | succ n ih =>
    rw [← sound (step_all n h),step_eval,ih (by omega),pow_succ,pow_succ]
    ring

theorem nu_eval (p : Configuration 11) (v : Vec) :
    value (nu p) v = (∑ e ∈ edges, value (trig (d p e - 1)) v / d p e) / 55 := by
  induction v with
  | nil => simp [value]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [value,ih,nu,trig,add_div,sum_add_distrib, mul_div_assoc,← mul_sum]

theorem powers_nu {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (n : ℕ) (h : n ≤ 24) :
    value (nu p) (powers n) = 8^n * applySeries (nu p) (powerChord n) := by
  rw [nu_eval,power_marginal hs hc,← mul_div_assoc,mul_sum]
  refine congrArg (fun x : ℝ => x/55) (sum_congr rfl fun e he => ?_)
  rw [powers_eval _ _ h,show 1+(d p e-1)=d p e by ring,d_sq hs,
    show 1-(2-2*dt p e)/2 = dt p e by ring,div_eq_iff (d_pos hc he).ne']
  ring

/-- Local slot 0 is one; use the physical ν₀ where the dropped ν₁ was. -/
def arg (p : Configuration 11) : ℕ → ℝ
  | 0 => 1
  | 1 => nu p 0
  | n+2 => nu p (n+2)

theorem pivot_eval {p : Configuration 11} (hc : NoCollisions p) (v : Vec) :
    value (arg p) (pivot v) = value (nu p) v := by
  induction v with
  | nil => simp [pivot,value]
  | cons a v ih =>
    obtain ⟨k,c⟩ := a
    unfold pivot at ih ⊢
    rw [List.flatMap_cons,value_append,ih]
    cases k with
    | zero => simp [value,arg]
    | succ k =>
      cases k with
      | zero => simp only [value, arg, nu_one hc, Int.cast_neg]; ring
      | succ k => simp [value,arg]

theorem weight_scale (l k : ℕ) (hl : l ≤ 24) :
    (weight l k : ℝ) * 8^(l-2*k) =
    (scaleL : ℝ) * (Thomson.Solid.signed l k : ℝ) / 2^l := by
  have h1 : (2:ℝ)^(24-l)*2^l = 2^24 := by rw [← pow_add,Nat.sub_add_cancel hl]
  have h2 : (8:ℝ)^(24-(l-2*k))*8^(l-2*k) = 8^24 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [weight,scaleL,scale0,eq_div_iff (by positivity)]
  push_cast
  linear_combination (10 * (Thomson.Solid.signed l k:ℝ) *
    8^(24-(l-2*k))*8^(l-2*k))*h1 +
    (10 * (Thomson.Solid.signed l k:ℝ) * 2^24)*h2

theorem generate_eval {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (l : ℕ) (hl : l ≤ 24) :
    value (arg p) (generate powers l) = scaleL * legRow (nu p) l := by
  rw [generate,value,value_sum,arg,Int.cast_natCast,legRow,mul_add,
    show (scale0:ℝ) * 1 = (scaleL:ℝ)*(1/10) by unfold scaleL; push_cast; ring,
    add_right_inj,← mul_div_assoc,mul_sum,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [value_scale,pivot_eval hc,powers_nu hs hc _ (by omega),← mul_assoc,weight_scale l k hl]
  ring

theorem costs_eval {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (i : ℕ) (hi : i < 24) :
    value (arg p) (costs (i+1)) = scaleL * legRow (nu p) (i+1) := by
  rw [← sound (cost_all i hi),generate_eval hs hc _ (by omega)]

theorem combine_eval {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (W : Nat → Nat) {b : Nat} {v : Vec} (h : certificate b (combine W costs) v) :
    value (arg p) v = scaleL * ∑ i ∈ range 24, (W (i+1):ℝ) * legRow (nu p) (i+1) := by
  rw [← sound h,combine,value_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [value_scale,costs_eval hs hc i (mem_range.mp hi)]
  push_cast
  ring

end
end Thomson.Radix.Curve
#print axioms Thomson.Radix.Curve.powers_nu
#print axioms Thomson.Radix.Curve.combine_eval

-- Begin PairModelCurvePhysical.lean

namespace Thomson.Radix.Curve
open Thomson.PairModel Finset
noncomputable section
set_option maxHeartbeats 1200000

def localArg (w : Window) (p : Configuration 11) (e : Edge) (k : ℕ) :=
  if k = 0 then (1:ℝ) else Mode.eval w p e (t24Mode e (550+k))

theorem localArg_eq (w : Window) (p : Configuration 11) (e : Edge) (k : ℕ)
    (hk : k ≤ 49) : localArg w p e k = arg p k := by
  cases k with
  | zero => simp [localArg,arg]
  | succ k =>
    rw [localArg,if_neg (by omega),t24Mode,if_pos (by omega),t24Global,
      if_neg (by omega),if_neg (by omega)]
    cases k with
    | zero => rfl
    | succ k => rw [if_neg (by omega),if_pos (by omega),show 550+(k+1+1)-550=k+2 by omega]; rfl

def pay (p : Configuration 11) (Q : ℕ) (v : Vec) :=
  value (arg p) v / ((scaleL:ℝ) * Q)

theorem price {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    {Q : ℕ} {W : ℕ → ℕ} {v : Vec} (h : 0 < Q ∧ certificate bW (combine W costs) v) :
    pay p Q v = (∑ i ∈ range 24, (W (i+1):ℝ) * legRow (nu p) (i+1)) / Q := by
  have hl : (scaleL : ℝ) ≠ 0 := by unfold scaleL scale0; norm_num
  rw [pay,combine_eval hs hc W h.2,mul_div_mul_left _ _ hl]

theorem positive {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    {Q : ℕ} {W : ℕ → ℕ} {v : Vec} (h : 0 < Q ∧ certificate bW (combine W costs) v) :
    0 ≤ pay p Q v := by
  rw [price hs hc h]
  exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (by positivity)
    (legRow_nonneg hs hc (mem_range.mp hi))) (by positivity)

theorem paid_six {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p) :
    0 ≤ pay p Q7 row7 ∧ 0 ≤ pay p Q8 row8 ∧ 0 ≤ pay p Q9 row9 ∧
    0 ≤ pay p Q10 row10 ∧ 0 ≤ pay p Q11 row11 ∧ 0 ≤ pay p Q12 row12 :=
  ⟨positive hs hc verified7, positive hs hc verified8, positive hs hc verified9,
    positive hs hc verified10, positive hs hc verified11, positive hs hc verified12⟩
end
end Thomson.Radix.Curve
#print axioms Thomson.Radix.Curve.localArg_eq
#print axioms Thomson.Radix.Curve.paid_six
