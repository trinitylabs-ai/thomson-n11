import PairModelPort
import BatchPairProj
import PairModelPort6
import PairModelPort7

-- Begin PairModelPortSound.lean

/-! One routing lemma shared by every T24 triple block. Empty columns
in the 25-row pure marginal table never act as dummy independent variables. -/
namespace Thomson.Radix.Port
open Finset Collection Mixed Four Thomson.Sem Thomson.PairModel Thomson.CapHigh
open Thomson.PairEdge (Config)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7200

theorem phi_eval (z : ℝ) (n : ℕ) (h : n ≤ 24) :
    value (Curve.trig z) (phi n) = 8^n*(1+z)*cheb n (1-(1+z)^2/2) := by
  have h0 : value (Curve.trig z) (phi 0) = 1+z := by simp [start.1,value,Curve.trig,cheb]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [h0,cheb]
    | 1 =>
      rw [← sound start.2,Curve.step_eval,h0]
      simp only [cheb]
      ring
    | k+2 =>
      rw [← sound (recur ⟨k,by omega⟩),follow,value_append,value_scale,value_scale,
        Curve.step_eval,ih (k+1) (by omega) (by omega),ih k (by omega) (by omega),
        cheb_succ_succ,pow_add,pow_add]
      push_cast
      ring

theorem phi_nu {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (n : ℕ) (h : n ≤ 24) :
    value (nu p) (phi n) = 8^n * mixedValue p (0,0,n) := by
  rw [Curve.nu_eval,mixed_one hs hc,pair_marginal hs hc,← mul_div_assoc,mul_sum]
  refine congrArg (fun x : ℝ => x/55) (sum_congr rfl fun e he => ?_)
  rw [phi_eval _ _ h,show 1+(d p e-1)=d p e by ring,d_sq hs,
    show 1-(2-2*dt p e)/2 = dt p e by ring,div_eq_iff (d_pos hc he).ne']
  ring

theorem inject_eval (w : Window) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) (e : Edge) (i : ℕ) (hi : allowSlot i = true) :
    value (Wire.tape w p e) (inject i) = 8^24 * sample p i := by
  by_cases h : i < 25
  · rw [inject,if_pos h,value_scale,Wire.glob_aux w p e _ (bounds ⟨i,h⟩),Curve.pivot_eval hc,
      phi_nu hs hc i (by omega),sample,tr24,
      show i/325=0 by omega,show i/25%13=0 by omega,show i%25=i by omega]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  simp only [allowSlot,if_neg h,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hi
  rw [inject,if_neg h,value,value,Rest.global_apply w p e _ hi.1.1 hi.1.2,
    hi.2,sample,add_zero]
  push_cast
  norm_num

theorem port_eq (w : Window) {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (e : Edge) {den : ℕ} {x : Vec} {a : Arm} (h : priced den x a) :
    a.1 * value (sample p) x = den * value (Wire.tape w p e) a.2 := by
  have ht := Ideal.agrees_eval h.2.2 (Wire.tape w p e)
  rw [value_scale,value_scale,image,Ideal.sorted_eval,send_eval (f:=allowSlot) h.2.1
    (inject_eval w hs hc e)] at ht
  push_cast at ht
  apply mul_left_cancel₀ (show (8:ℝ)^24 ≠ 0 by positivity)
  linear_combination ht

theorem main (w : Window) {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (e : Edge) {den : ℕ} {x : Vec} {a : Arm} (h : priced den x a)
    (hd : 0 < den) (hn : 0 ≤ value (sample p) x) :
    0 ≤ price (Wire.tape w p e) a := by
  apply div_nonneg _ (by positivity)
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hd)
  rw [← port_eq w hs hc e h]
  positivity

theorem fourier {w v : Window} {p : Config} {e : Edge} {m : ℝ} (h : Support v p m e)
    {x y t : Vec} {q : ℕ} {a : Arm} (hb : Four.Built 0 x y)
    (hf : family x t) (hp : priced (bDen q) t a) (hq : 0 < q) :
    0 ≤ price (Wire.tape w p e) a :=
  main w h.unit h.separated e hp (by unfold bDen; positivity) (family_ok h hb hf)
end
end Thomson.Radix.Port
#print axioms Thomson.Radix.Port.fourier

-- Begin PairModelPortCases.lean

namespace Thomson.Radix.Port
open Collection Wire Four Thomson.PairModel Thomson.FixedRows.B6
open Thomson.PairEdge (Config)
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1700000

theorem pos6 {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e) :
    0 ≤ price (Collection.B6.TX p e) bv6 :=
  fourier (w:=wB) h Win6.ok0 Win6.ready paid6 (by decide +kernel)

theorem pos7 {p : Config} {m : ℝ} {e : Edge} (h : Support w7 p m e) :
    0 ≤ price (tape w7 p e) U7.bv :=
  fourier h Win7.ok0 Win7.ready paid7 (by decide +kernel)

end
end Thomson.Radix.Port
#print axioms Thomson.Radix.Port.pos6
#print axioms Thomson.Radix.Port.pos7
