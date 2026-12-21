import WTrig
namespace Sine725
open WTrig Real Set
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
private lemma inc (f g : ℝ → ℝ) (h : ∀ t : ℝ, HasDerivAt f (g t) t)
    (e : f 0 = 0) (hg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have m : MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 0)
    · exact fun t _ => (h t).continuousAt.continuousWithinAt
    · exact fun t _ => (h t).hasDerivWithinAt
    · exact fun t ht => hg t (interior_subset ht)
  intro t ht
  simpa only [e] using m (show (0:ℝ) ∈ Ici 0 from (le_refl (0:ℝ))) (show t ∈ Ici 0 from ht) ht

theorem h8 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -cos t + 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 :=
  inc _ _ (fun t => by
    convert ((((((Real.hasDerivAt_cos t).neg).add_const 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24)).sub (((hasDerivAt_id' t).pow 6).div_const 720)).add (((hasDerivAt_id' t).pow 8).div_const 40320) using 1
    all_goals norm_num <;> ring) (by norm_num) WTrig.h7
theorem h9 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -sin t + t^1 / 1 - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 :=
  inc _ _ (fun t => by
    convert ((((((Real.hasDerivAt_sin t).neg).add (((hasDerivAt_id' t).pow 1).div_const 1)).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add (((hasDerivAt_id' t).pow 5).div_const 120)).sub (((hasDerivAt_id' t).pow 7).div_const 5040)).add (((hasDerivAt_id' t).pow 9).div_const 362880) using 1
    all_goals norm_num <;> ring) (by norm_num) h8
def topR (t c : ℝ) := t*(60-7*t^2)+c^4*t^2*(5*t-4*c)/86
theorem sine {t c : ℝ} (hc : 0 ≤ c) (ht : -3/2 ≤ t) (hu : t ≤ 3/2)
    (hl : -5*t ≤ 8*c) : topR t c / (60+3*t^2) ≤ sin t := by
  apply (div_le_iff₀ (by positivity : 0 < (60:ℝ)+3*t^2)).mpr
  unfold topR
  rcases le_total 0 t with hp|hn
  · have h := mul_nonneg (WTrig.h7 _ hp) (show (0:ℝ) ≤ 60+3*t^2 by positivity)
    have a := mul_nonneg (pow_nonneg hp 7) (show (0:ℝ) ≤ 66-3*t^2-5040/86 by nlinarith)
    have b : 0 ≤ t^2*(t-c)^2*(t^3+2*c*t^2+3*c^2*t+4*c^3) := by positivity
    linarith only [h,a,b]
  · let x := -t
    have hx : 0 ≤ x := neg_nonneg.mpr hn
    have hy : x ≤ 3/2 := by unfold x;linarith
    have hz : 5*x/8 ≤ c := by unfold x;linarith
    have a := mul_nonneg (h9 _ hx) (show (0:ℝ) ≤ 60+3*x^2 by positivity)
    have b := mul_nonneg (pow_nonneg hx 9) (show (0:ℝ) ≤ 3*72-(60+3*x^2) by nlinarith)
    have d : (5*x/8)^4*x^2*(5*x+4*(5*x/8)) ≤ c^4*x^2*(5*x+4*c) := by gcongr
    have h7x := pow_nonneg hx 7
    unfold x at a b d h7x
    rw [Real.sin_neg] at a
    linarith only [a,b,d,h7x]
theorem bcos {up : Bool} {p fee b c : ℝ} (hc : 0 ≤ c) (hb : b ≤ 3/2) (hg : 5*b ≤ 8*c)
    (lo : -b ≤ tr up p fee) (hi : tr up p fee ≤ 3/2) :
    topR (tr up p fee) c / (60+3*(tr up p fee)^2) ≤ sgn up (cos (target up p fee)) + 1/1000000 := by
  have h := sine hc (by linarith : -3/2 ≤ tr up p fee) hi (by linarith)
  have h1 := Real.abs_sin_sub_sin_le (tr up p fee) (sgn up (π/2-target up p fee))
  have h2 : |tr up p fee - sgn up (π/2-target up p fee)| ≤ 1/1000000 := by
    cases up <;> simp only [sgn,target,tr, Bool.false_eq_true,if_false,if_true]
    all_goals apply abs_le.mpr;constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6]
  have h3 := le_of_abs_le (h1.trans h2)
  have hr : sin (sgn up (π/2-target up p fee)) = sgn up (cos (target up p fee)) := by
    cases up <;> simp only [sgn,Bool.false_eq_true,if_true,if_false,Real.sin_neg,Real.sin_pi_div_two_sub]
  rw [hr] at h3
  linarith
end
end Sine725
#print axioms Sine725.bcos
