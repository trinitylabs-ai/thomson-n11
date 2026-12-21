import SineTrig
namespace TrigSharp725
open WTrig Real Set
noncomputable section
set_option maxHeartbeats 10000000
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

theorem h10 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2 / 2 - t^4 / 24 + t^6 / 720 - t^8 / 40320 + t^10 / 3628800 :=
  inc (fun t => cos t - 1 + t^2 / 2 - t^4 / 24 + t^6 / 720 - t^8 / 40320 + t^10 / 3628800) _ (fun t => by
    convert ((((((Real.hasDerivAt_cos t).sub_const 1).add (((hasDerivAt_id' t).pow 2).div_const 2)).sub (((hasDerivAt_id' t).pow 4).div_const 24)).add (((hasDerivAt_id' t).pow 6).div_const 720)).sub (((hasDerivAt_id' t).pow 8).div_const 40320)).add (((hasDerivAt_id' t).pow 10).div_const 3628800) using 1
    all_goals norm_num <;> ring) (by norm_num) Sine725.h9
theorem h11 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t^1 / 1 + t^3 / 6 - t^5 / 120 + t^7 / 5040 - t^9 / 362880 + t^11 / 39916800 :=
  inc (fun t => sin t - t^1 / 1 + t^3 / 6 - t^5 / 120 + t^7 / 5040 - t^9 / 362880 + t^11 / 39916800) _ (fun t => by
    convert ((((((Real.hasDerivAt_sin t).sub (((hasDerivAt_id' t).pow 1).div_const 1)).add (((hasDerivAt_id' t).pow 3).div_const 6)).sub (((hasDerivAt_id' t).pow 5).div_const 120)).add (((hasDerivAt_id' t).pow 7).div_const 5040)).sub (((hasDerivAt_id' t).pow 9).div_const 362880)).add (((hasDerivAt_id' t).pow 11).div_const 39916800) using 1
    all_goals norm_num <;> ring) (by norm_num) h10

def poly (t : ℝ) := t-t^3/6+t^5/120-t^7/5040+t^9/362880
def top (t : ℝ) := t*(10000329-1142474*t^2)
def bot (t : ℝ) := 10000000+526599*t^2
theorem taylor {t : ℝ} (lo : -(21:ℝ)/20 ≤ t) (hi : t ≤ 21/20) :
    poly t ≤ sin t + 43/1000000000 := by
  unfold poly
  rcases le_total 0 t with ht|ht
  · have hp := pow_le_pow_left₀ ht hi 11
    linarith only [hp,h11 t ht]
  · have hh := Sine725.h9 (-t) (by linarith)
    rw [sin_neg] at hh
    linarith only [hh]

private theorem unitBound (x p q : ℝ) (hx : x^2 ≤ 1)
    (h : p^2 + (1-x^2)*q^2 = 1) : -1 ≤ p ∧ p ≤ 1 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg q)
  constructor <;> nlinarith [sq_nonneg (p+1),sq_nonneg (p-1)]

theorem envelope {t : ℝ} (lo : -(21:ℝ)/20 ≤ t) (hi : t ≤ 21/20) :
    top t - bot t*poly t ≤ 4931/100 := by
  let x := 20*t/21
  have hx : x^2 ≤ 1 := by
    unfold x
    nlinarith [mul_nonneg (by linarith : 0 ≤ t+21/20) (by linarith : 0 ≤ 21/20-t)]
  have v1 := unitBound x ((1:ℝ)*x^1) ((1:ℝ)*x^0) hx (by ring)
  have v3 := unitBound x ((-3:ℝ)*x^1 + (4:ℝ)*x^3) ((-1:ℝ)*x^0 + (4:ℝ)*x^2) hx (by ring)
  have v5 := unitBound x ((5:ℝ)*x^1 + (-20:ℝ)*x^3 + (16:ℝ)*x^5) ((1:ℝ)*x^0 + (-12:ℝ)*x^2 + (16:ℝ)*x^4) hx (by ring)
  have v7 := unitBound x ((-7:ℝ)*x^1 + (56:ℝ)*x^3 + (-112:ℝ)*x^5 + (64:ℝ)*x^7) ((-1:ℝ)*x^0 + (24:ℝ)*x^2 + (-80:ℝ)*x^4 + (64:ℝ)*x^6) hx (by ring)
  have v9 := unitBound x ((9:ℝ)*x^1 + (-120:ℝ)*x^3 + (432:ℝ)*x^5 + (-576:ℝ)*x^7 + (256:ℝ)*x^9) ((1:ℝ)*x^0 + (-40:ℝ)*x^2 + (240:ℝ)*x^4 + (-448:ℝ)*x^6 + (256:ℝ)*x^8) hx (by ring)
  have v11 := unitBound x ((-11:ℝ)*x^1 + (220:ℝ)*x^3 + (-1232:ℝ)*x^5 + (2816:ℝ)*x^7 + (-2816:ℝ)*x^9 + (1024:ℝ)*x^11) ((-1:ℝ)*x^0 + (60:ℝ)*x^2 + (-560:ℝ)*x^4 + (1792:ℝ)*x^6 + (-2304:ℝ)*x^8 + (1024:ℝ)*x^10) hx (by ring)
  unfold top bot poly
  unfold x at *
  linarith only [v1.2, v3.2, v5.1, v7.1, v9.2, v11.1]

theorem sine {t : ℝ} (lo : -(21:ℝ)/20 ≤ t) (hi : t ≤ 21/20) :
    top t / bot t ≤ sin t + 5/1000000 := by
  have hb : 10000000 ≤ bot t := by unfold bot; nlinarith [sq_nonneg t]
  apply (div_le_iff₀ (by linarith : 0 < bot t)).mpr
  have hh := mul_le_mul_of_nonneg_left (taylor lo hi) (by linarith : 0 ≤ bot t)
  linarith only [hh,hb,envelope lo hi]
theorem bcos {up : Bool} {p fee : ℝ}
    (lo : -(21:ℝ)/20 ≤ tr up p fee) (hi : tr up p fee ≤ 21/20) :
    top (tr up p fee) / bot (tr up p fee) ≤ sgn up (cos (target up p fee)) + 6/1000000 := by
  have h := sine lo hi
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
end TrigSharp725
#print axioms TrigSharp725.bcos
