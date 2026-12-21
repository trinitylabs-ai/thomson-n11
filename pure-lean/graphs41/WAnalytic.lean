import WDen
import WTrig
namespace Wide
open Real WTrig
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
def geo (x y z : ℝ) := 1+2*(x*y)*z - (x^2+(y^2+z^2)) -
  (Box725.lowh:ℝ)/(Anchor725.D:ℝ)*(4*((1-x)*(1-y)) - (1+z-(x+y))^2)
def raw (m h N t g : ℝ) (e L : Nat) := WDen.numerator m h * (t*(60-7*t^2)) -
    (N + (e:ℝ)/1000000*m + (L:ℝ)/1000000*g) * WDen.denominator m h * (60+3*t^2)
def result (ch up : Bool) (x y z p fee : ℝ) :=
  let a := arccos (WDen.top ch x y z / √(WDen.bottom ch x y))
  0 ≤ fee + if up then p-a else a-p
theorem analytic {ch up : Bool} {x y z p fee : ℝ} {j e L : Nat}
    (hx : WDen.valid x) (hy : WDen.valid y)
    (hf : L = 0 ∨ 0 ≤ geo x y z) (h : bounds j e = true)
    (lo : -(j:ℝ)/1000 ≤ tr up p fee) (hi : tr up p fee ≤ 3/2)
    (hp : 0 ≤ raw (WDen.m ch x y) (WDen.h ch x y) (sgn up (WDen.top ch x y z))
      (tr up p fee) (geo x y z) e L) : result ch up x y z p fee := by
  rw [bounds,decide_eq_true_eq] at h
  have h0 : (j:ℝ) ≤ 1500 := by exact_mod_cast h.1
  have h1 : (60:ℝ)*(2400*1000^7)+1000000*(j:ℝ)^7 ≤ (e:ℝ)*(2400*1000^7) := by
    exact_mod_cast h.2
  let b := (j:ℝ)/1000
  let c := sgn up (cos (target up p fee))
  let m := WDen.m ch x y
  let k := WDen.h ch x y
  let v := √(WDen.bottom ch x y)
  let t := tr up p fee
  let N := sgn up (WDen.top ch x y z)
  let err := b^7/2400 + 1/1000000
  have he : err + 50/1000000 ≤ (e:ℝ)/1000000 := by unfold err b;linarith only [h1]
  obtain ⟨hm,hd,hv,hv1,hv2,hv3⟩ := WDen.given ch hx hy
  have ha : N + (e:ℝ)/1000000*m + (L:ℝ)/1000000*geo x y z ≤ rat t * WDen.estimate m k := by
    unfold rat WDen.estimate
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (by positivity : (0:ℝ)<60+3*t^2) hd)]
    change 0 ≤ raw m k N t (geo x y z) e L at hp
    unfold raw at hp
    linarith only [hp]
  have hg : 0 ≤ (L:ℝ)/1000000*geo x y z := by
    rcases hf with rfl|hf
    · simp
    · positivity
  have hc : c ≤ 1 := by
    unfold c sgn; split
    · exact neg_le.mpr (Real.neg_one_le_cos _)
    · exact Real.cos_le_one _
  have hb : rat t ≤ c + err := bcos (b:=b) (by unfold b; positivity)
    (by unfold b;rw [← neg_div];exact lo) hi
  have hn : N ≤ c * v := by
    have h2 := mul_le_mul_of_nonneg_right hb (hv.le.trans hv1)
    have h3 := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ err by unfold err b;positivity)
    have h4 := mul_le_mul_of_nonneg_right he hm.le
    have h5 := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv1)
    linarith only [ha,hg,h2,h3,h4,h5,hv3]
  have hc' : 0 ≤ target up p fee ∧ target up p fee ≤ π := by
    cases up <;> simp only [tr,sgn,target,Bool.false_eq_true,if_false,if_true] at lo hi ⊢
    all_goals constructor <;> linarith only [lo,hi,h0,Real.pi_gt_d6]
  unfold N c at hn
  unfold result
  cases up <;> simp only [sgn,Bool.false_eq_true,if_false,if_true] at hn ⊢
  · have hh := Real.arccos_le_arccos ((div_le_iff₀ hv).mpr hn)
    rw [Real.arccos_cos hc'.1 hc'.2] at hh
    simp only [target,Bool.false_eq_true,if_false] at hh
    linarith only [hh]
  · rw [neg_mul,neg_le_neg_iff] at hn
    have hh := Real.arccos_le_arccos ((le_div_iff₀ hv).mpr hn)
    rw [Real.arccos_cos hc'.1 hc'.2] at hh
    simp only [target,if_true] at hh
    linarith only [hh]
end
end Wide
#print axioms Wide.analytic
