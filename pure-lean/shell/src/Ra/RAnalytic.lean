import RCode
import RDen
import SineTrig
import WAnalytic
namespace Refined725
open Sine725
open Wide WTrig Real
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
def newRaw (m h N t g : ℝ) (e L : Nat) := RDen.numerator m h * (topR t ((e:ℝ)/16)) -
    (N + (2:ℝ)/1000000*m + (L:ℝ)/1000000*g) * RDen.denominator m h * (60+3*t^2)
theorem analytic {ch up : Bool} {x y z p fee : ℝ} {j e L : Nat}
    (hx : WDen.valid x) (hy : WDen.valid y)
    (hf : L = 0 ∨ 0 ≤ geo x y z) (h : accepted j e = true)
    (lo : -(j:ℝ)/1000 ≤ tr up p fee) (hi : tr up p fee ≤ 3/2)
    (hp : 0 ≤ newRaw (WDen.m ch x y) (WDen.h ch x y) (sgn up (WDen.top ch x y z))
      (tr up p fee) (geo x y z) e L) : result ch up x y z p fee := by
  rw [accepted,decide_eq_true_eq] at h
  have h0 : (j:ℝ) ≤ 1500 := by exact_mod_cast h.1
  have h1 : (j:ℝ) ≤ e*(100:ℝ) := by exact_mod_cast h.2
  let b := (j:ℝ)/1000
  let c := sgn up (cos (target up p fee))
  let m := WDen.m ch x y
  let k := WDen.h ch x y
  let v := √(WDen.bottom ch x y)
  let t := tr up p fee
  let N := sgn up (WDen.top ch x y z)
  let err : ℝ := 1/1000000
  obtain ⟨hm,hd,hv,hv1,hv3⟩ := RDen.given ch hx hy
  have ha : N + (2:ℝ)/1000000*m + (L:ℝ)/1000000*geo x y z ≤ topR t ((e:ℝ)/16) / (60+3*t^2) * RDen.estimate m k := by
    unfold RDen.estimate
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (by positivity : (0:ℝ)<60+3*t^2) hd)]
    change 0 ≤ newRaw m k N t (geo x y z) e L at hp
    unfold newRaw at hp
    linarith only [hp]
  have hg : 0 ≤ (L:ℝ)/1000000*geo x y z := by
    rcases hf with rfl|hf
    · simp
    · positivity
  have hc : c ≤ 1 := by
    unfold c sgn; split
    · exact neg_le.mpr (Real.neg_one_le_cos _)
    · exact Real.cos_le_one _
  have hb : topR t ((e:ℝ)/16) / (60+3*t^2) ≤ c + err := Sine725.bcos (b:=b) (by positivity) (by unfold b;linarith) (by unfold b;linarith)
    (by unfold b;rw [← neg_div];exact lo) hi
  have hn : N ≤ c * v := by
    let r := topR t ((e:ℝ)/16) / (60+3*t^2)
    have h2 := mul_le_mul_of_nonneg_right hb hv.le
    have h3 : v ≤ m := by
      obtain ⟨_,_,_,a,b,_⟩ := WDen.given ch hx hy
      exact a.trans b
    have h4 : r ≤ 1 := (sine (t:=t) (c:=(e:ℝ)/16) (by positivity)
      (by unfold t; linarith [lo]) hi (by unfold t; linarith [lo])).trans (Real.sin_le_one _)
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hv1)
    change 0 < v at hv
    change RDen.estimate m k - v ≤ 1/1000000*m at hv3
    change r*v ≤ (c + err)*v at h2
    change r*(RDen.estimate m k - v) ≤ _ at h5
    change N + 2/1000000*m + _ ≤ r*RDen.estimate m k at ha
    unfold err at h2
    linarith only [ha,hg,h2,h3,h5,hv3]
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
end Refined725
#print axioms Refined725.analytic
