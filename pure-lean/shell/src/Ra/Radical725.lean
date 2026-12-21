import AngleSlope725

/- A and B may have either sign.  Two polynomial comparisons suffice
   for the signed sqrt bound, without squaring an unknown-sign term. -/
namespace Thomson.Graph18.Joined.Envelope725
open Real Set
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async true

theorem clean {g a b x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hy : 0 ≤ y)
    (hl : 0 ≤ x*a + g*y*b) (hu : 0 ≤ y*a + x*b) : 0 ≤ a + b*√g := by
  have hx' : 0 < x + √g*y := add_pos_of_pos_of_nonneg hx (mul_nonneg (sqrt_nonneg _) hy)
  apply nonneg_of_mul_nonneg_right _ hx'
  have eq : (x + √g*y)*(a + b*√g) = (x*a + g*y*b) + √g*(y*a + x*b) := by
    calc
      _ = x*a + (√g)^2*y*b + √g*(y*a + x*b) := by ring
      _ = _ := by rw [Real.sq_sqrt hg.le]
  rw [eq]
  exact add_nonneg hl (mul_nonneg (sqrt_nonneg _) hu)

def pow4A (g s : ℝ) := g^2 + 6*g*s^2 + s^4
def pow4B (g s : ℝ) := 4*s*(g+s^2)

theorem clean4 {g a b s : ℝ} (hg : 0 < g) (hs : 0 < s)
    (hl : 0 ≤ pow4A g s * a + g * pow4B g s * b)
    (hu : 0 ≤ pow4B g s * a + pow4A g s * b) : 0 ≤ a + b*√g := by
  exact clean (x:=pow4A g s) (y:=pow4B g s) hg (by unfold pow4A;positivity) (by unfold pow4B;positivity) hl hu

def partA (sg n v dn dv : ℝ) := sg*(n*dv-2*dn*v)
def partB (sg e v dp : ℝ) := 2*v*(e-sg*dp)

theorem slope_poly {sg e v n dn dv dp s : ℝ}
    (hg : 0 < v-n^2) (hs : 0 < s)
    (hl : 0 ≤ pow4A (v-n^2) s * partA sg n v dn dv +
       (v-n^2) * pow4B (v-n^2) s * partB sg e v dp)
    (hu : 0 ≤ pow4B (v-n^2) s * partA sg n v dn dv +
       pow4A (v-n^2) s * partB sg e v dp) :
    -e ≤ sg*(speed n v dn dv - dp) := by
  have hv := lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hg)
  have h := clean4 hg hs hl hu
  have hpos : 0 < 2*v*√(v-n^2) := mul_pos (by positivity) (Real.sqrt_pos.mpr hg)
  have eq : (sg*(speed n v dn dv - dp) - -e)*(2*v*√(v-n^2)) =
      partA sg n v dn dv + partB sg e v dp * √(v-n^2) := by
    unfold partA partB speed
    rw [mul_sub sg (_ / _) dp,sub_mul,sub_mul,
      mul_assoc sg (_ / _) _,div_mul_cancel₀ _ hpos.ne']
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (eq.symm ▸ h) hpos)
end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.clean
#print axioms Thomson.Graph18.Joined.Envelope725.slope_poly

