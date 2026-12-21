import ChebAngle725
import RAnalytic
namespace Curve725
open Sine725 Wide WTrig Real
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12500
theorem capOne {t : ℝ} (lo : -(21:ℝ)/20 ≤ t) (hi : t ≤ 21/20) :
    TrigSharp725.top t / TrigSharp725.bot t ≤ 1 := by
  unfold TrigSharp725.top TrigSharp725.bot
  apply (div_le_iff₀ (by positivity : (0:ℝ)<10000000+526599*t^2)).mpr
  by_cases h : t ≤ 0
  · have hh : 0 ≤ 10000329-1142474*t^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0 ≤ t+21/20)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hh, sq_nonneg t]
  · have ht := le_of_not_ge h
    rcases le_total t (19/20) with ha | ha
    · linarith only [ha,pow_nonneg ht 3,sq_nonneg t]
    · linarith only [hi,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19/20) ha 3,sq_nonneg t]
def curveRaw (m h N t g : ℝ) (e L : Nat) := RDen.numerator m h * (TrigSharp725.top t) -
    (N + (7:ℝ)/1000000*m + (L:ℝ)/1000000*g) * RDen.denominator m h * (TrigSharp725.bot t)
theorem analyticC {ch up : Bool} {x y z p fee : ℝ} {j e L : Nat}
    (hx : WDen.valid x) (hy : WDen.valid y)
    (hf : L = 0 ∨ 0 ≤ geo x y z) (h : accepted j e = true)
    (lo : -(21:ℝ)/20 ≤ tr up p fee) (hi : tr up p fee ≤ 21/20)
    (hp : 0 ≤ curveRaw (WDen.m ch x y) (WDen.h ch x y) (sgn up (WDen.top ch x y z))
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
  let err : ℝ := 6/1000000
  obtain ⟨hm,hd,hv,hv1,hv3⟩ := RDen.given ch hx hy
  have ha : N + (7:ℝ)/1000000*m + (L:ℝ)/1000000*geo x y z ≤ TrigSharp725.top t / (TrigSharp725.bot t) * RDen.estimate m k := by
    unfold RDen.estimate
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (by unfold TrigSharp725.bot; positivity : (0:ℝ)<TrigSharp725.bot t) hd)]
    change 0 ≤ curveRaw m k N t (geo x y z) e L at hp
    unfold curveRaw at hp
    linarith only [hp]
  have hg : 0 ≤ (L:ℝ)/1000000*geo x y z := by
    rcases hf with rfl|hf
    · simp
    · positivity
  have hc : c ≤ 1 := by
    unfold c sgn; split
    · exact neg_le.mpr (Real.neg_one_le_cos _)
    · exact Real.cos_le_one _
  have hb : TrigSharp725.top t / (TrigSharp725.bot t) ≤ c + err := TrigSharp725.bcos lo hi
  have hn : N ≤ c * v := by
    let r := TrigSharp725.top t / (TrigSharp725.bot t)
    have h2 := mul_le_mul_of_nonneg_right hb hv.le
    have h3 : v ≤ m := by
      obtain ⟨_,_,_,a,b,_⟩ := WDen.given ch hx hy
      exact a.trans b
    have h4 : r ≤ 1 := capOne lo hi
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr hv1)
    change 0 < v at hv
    change RDen.estimate m k - v ≤ 1/1000000*m at hv3
    change r*v ≤ (c + err)*v at h2
    change r*(RDen.estimate m k - v) ≤ _ at h5
    change N + 7/1000000*m + _ ≤ r*RDen.estimate m k at ha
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
end Curve725
#print axioms Curve725.analyticC
