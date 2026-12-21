import PAngle
import WCode
namespace WTrig
open Real Set
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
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
theorem h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - cos t :=
  fun t _ => sub_nonneg.mpr (cos_le_one t)

theorem h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -sin t + t^1 / 1 :=
  inc (fun t => -sin t + t^1 / 1) _ (fun t => by
    convert ((Real.hasDerivAt_sin t).neg).add (((hasDerivAt_id' t).pow 1).div_const 1) using 1
    all_goals norm_num <;> ring) (by norm_num) h0
theorem h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2 / 2 :=
  inc (fun t => cos t - 1 + t^2 / 2) _ (fun t => by
    convert ((Real.hasDerivAt_cos t).sub_const 1).add (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    all_goals norm_num <;> ring) (by norm_num) h1
theorem h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t^1 / 1 + t^3 / 6 :=
  inc (fun t => sin t - t^1 / 1 + t^3 / 6) _ (fun t => by
    convert ((Real.hasDerivAt_sin t).sub (((hasDerivAt_id' t).pow 1).div_const 1)).add (((hasDerivAt_id' t).pow 3).div_const 6) using 1
    all_goals norm_num <;> ring) (by norm_num) h2
theorem h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -cos t + 1 - t^2 / 2 + t^4 / 24 :=
  inc (fun t => -cos t + 1 - t^2 / 2 + t^4 / 24) _ (fun t => by
    convert ((((Real.hasDerivAt_cos t).neg).add_const 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24) using 1
    all_goals norm_num <;> ring) (by norm_num) h3
theorem h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ -sin t + t^1 / 1 - t^3 / 6 + t^5 / 120 :=
  inc (fun t => -sin t + t^1 / 1 - t^3 / 6 + t^5 / 120) _ (fun t => by
    convert ((((Real.hasDerivAt_sin t).neg).add (((hasDerivAt_id' t).pow 1).div_const 1)).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add (((hasDerivAt_id' t).pow 5).div_const 120) using 1
    all_goals norm_num <;> ring) (by norm_num) h4
theorem h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2 / 2 - t^4 / 24 + t^6 / 720 :=
  inc (fun t => cos t - 1 + t^2 / 2 - t^4 / 24 + t^6 / 720) _ (fun t => by
    convert ((((Real.hasDerivAt_cos t).sub_const 1).add (((hasDerivAt_id' t).pow 2).div_const 2)).sub (((hasDerivAt_id' t).pow 4).div_const 24)).add (((hasDerivAt_id' t).pow 6).div_const 720) using 1
    all_goals norm_num <;> ring) (by norm_num) h5
theorem h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t^1 / 1 + t^3 / 6 - t^5 / 120 + t^7 / 5040 :=
  inc (fun t => sin t - t^1 / 1 + t^3 / 6 - t^5 / 120 + t^7 / 5040) _ (fun t => by
    convert ((((Real.hasDerivAt_sin t).sub (((hasDerivAt_id' t).pow 1).div_const 1)).add (((hasDerivAt_id' t).pow 3).div_const 6)).sub (((hasDerivAt_id' t).pow 5).div_const 120)).add (((hasDerivAt_id' t).pow 7).div_const 5040) using 1
    all_goals norm_num <;> ring) (by norm_num) h6
def rat (t : ℝ) := t*(60-7*t^2)/(60+3*t^2)
theorem bound {t b : ℝ} (h0 : 0 ≤ b) (ht : -b ≤ t) (hu : t ≤ 3/2) :
    rat t ≤ sin t + b^7/2400 := by
  unfold rat
  apply (div_le_iff₀ (by positivity : 0 < (60:ℝ)+3*t^2)).mpr
  rcases le_total 0 t with h|h
  · have aux := mul_nonneg (h7 t h) (show (0:ℝ) ≤ 60+3*t^2 by positivity)
    have a := mul_nonneg (pow_nonneg h 7) (show (0:ℝ) ≤ 126-(60+3*t^2) by nlinarith)
    have c := mul_nonneg (pow_nonneg h0 7) (show (0:ℝ) ≤ 60+3*t^2 by positivity)
    linarith only [aux,a,c]
  · have aux := mul_nonneg (h5 (-t) (by linarith)) (show (0:ℝ) ≤ 60+3*t^2 by positivity)
    rw [Real.sin_neg] at aux
    have a : (-t)^7 ≤ b^7 := by gcongr <;> linarith
    have c := mul_nonneg (pow_nonneg h0 7) (sq_nonneg t)
    linarith only [aux,a,c]
def sgn (up : Bool) (x : ℝ) : ℝ := if up then -x else x
def tr (up : Bool) (p fee : ℝ) := sgn up (15707960/10000000-p) + fee
def target (up : Bool) (p fee : ℝ) := if up then p+fee else p-fee
theorem bcos {up : Bool} {p fee b : ℝ} (hb : 0 ≤ b)
    (lo : -b ≤ tr up p fee) (hi : tr up p fee ≤ 3/2) :
    rat (tr up p fee) ≤ sgn up (cos (target up p fee)) + (b^7/2400 + 1/1000000) := by
  have h := bound hb lo hi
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
end WTrig
#print axioms WTrig.bcos
