import Archived725
/- The legacy OBBT domain needs more than the four-place cosine estimate.
   Obtain the bound once for every face of every graph at 51.5 degrees. -/
namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs Real
open Thomson.Graph18
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def scl : ℤ := 2^212
def advance (j : ℤ) := 2*(max 0 j)^2/scl-scl
def iterate : ℕ → ℤ
| 0 => 6582018229284824168619876180386486270221601915418380230159338661
| n+1 => advance (iterate n)
noncomputable def θ : ℝ := 103/2 * π / 180

private theorem twice {x : ℝ} (c : ℤ) (hx : 0 ≤ cos x)
    (h : (c:ℝ) ≤ cos x * scl) :
    (advance c : ℝ) ≤ cos (2*x) * scl := by
  have hs : 0 < (scl:ℝ) := by norm_num [scl]
  have lo : ((max 0 c:ℤ):ℝ) ≤ cos x * scl := by
    rw [Int.cast_max,Int.cast_zero]
    exact max_le (mul_nonneg hx hs.le) h
  have hp : (0:ℝ) ≤ ((max 0 c:ℤ):ℝ) := by exact_mod_cast le_max_left (0:ℤ) c
  have he := pow_le_pow_left₀ hp lo 2
  have div := AngInt.floor_mul (2*(max 0 c)^2) (show scl ≠ 0 by norm_num [scl])
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at div
  rw [advance, Int.cast_sub, Real.cos_two_mul]
  apply le_of_mul_le_mul_right _ hs
  linarith only [div,he]

private theorem iter_bound (n : ℕ) (hn : n ≤ 41) :
    (iterate n : ℝ) ≤ cos (θ / 2^41 * 2^n) * scl := by
  induction n with
  | zero =>
    rw [iterate,pow_zero,mul_one]
    have up : θ ≤ 103/2 * 3.14159265358979323847 / 180 := by
      unfold θ
      linarith only [Real.pi_lt_d20]
    have pos : 0 ≤ θ := by unfold θ; positivity
    have hp := pow_le_pow_left₀ pos up 2
    have h : (1-(θ / 2^41)^2/2) ≤ Real.cos (θ / 2^41) := Real.one_sub_sq_div_two_le_cos
    norm_num [scl] at hp h ⊢
    linarith only [h,hp]
  | succ n ih =>
    have h : 0 ≤ θ / 2^41 * 2^n := by unfold θ; positivity
    have e : θ / 2^41 * 2^n ≤ π / 2 := by
      have ht : 0 ≤ θ := by unfold θ; positivity
      have hs : θ ≤ π/2 := by unfold θ; linarith only [Real.pi_pos]
      have hp : (2:ℝ)^n ≤ 2^41 := pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hn)
      have he := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ θ / 2^41 by positivity)
      linarith only [he,hs]
    have k := cos_nonneg_of_neg_pi_div_two_le_of_le
      ((show -(π/2) ≤ (0:ℝ) by linarith only [Real.pi_pos]).trans h) e
    rw [iterate,show θ / 2^41 * 2^(n+1) = 2*(θ / 2^41 * 2^n) by ring]
    exact twice _ k (ih (Nat.le_of_succ_le hn))

theorem sharp_cos {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 103/2) :
    (4097402686345430361301984735742983578572331697785102359265429982:ℝ)/2^212 ≤ Real.cos (r*π/180) := by
  have ih := iter_bound 41 le_rfl
  have hv : iterate 41 = 4097402686345430361301984735742983578572331697785102359265429982 := by decide +kernel
  rw [hv,div_mul_cancel₀ _ (by norm_num : (2:ℝ)^41 ≠ 0)] at ih
  have cmp : cos θ ≤ cos (r*π/180) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · unfold θ; linarith only [Real.pi_pos]
    · unfold θ; gcongr
  norm_num [scl] at ih
  linarith only [ih,cmp]

theorem sharp_face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {f : Face} (hf : f ∈ fs) {i j k : Fin 11}
    (hi : i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2)
    (hk : k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) :
    (-1062301319319656176876:ℝ)/4722366482869645213696 ≤ dot (p i) (p j) ∧
    0 ≤ shifted (1830032581774994518410/4722366482869645213696) (dot (p i) (p j))
      (dot (p i) (p k)) (dot (p j) (p k)) := by
  obtain ⟨hs,_,supp,_,_,_,r,hr,hR⟩ := hp
  obtain ⟨n,hn,_,hb,hc,hu⟩ := supp f hf
  have plane (m : Fin 11) (hm : m=f.1 ∨ m=f.2.1 ∨ m=f.2.2) :
      dot n (p m) = dot n (p f.1) := by
    rcases hm with rfl|rfl|rfl
    · rfl
    · exact hb
    · exact hc
  have ht : (4097402686345430361301984735742983578572331697785102359265429982:ℝ)/2^212 ≤ dot n (p i) := by
    rw [plane i hi]
    exact (sharp_cos hr.1 hR).trans (DegreeHigh.height_ge hr hn hu)
  have hs0 : 0 < dot n (p i) := lt_of_lt_of_le (by norm_num) ht
  have hs2 : (1830032581774994518410:ℝ)/4722366482869645213696 ≤ dot n (p i)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 2)
  have hj' := (plane j hj).trans (plane i hi).symm
  have hk' := (plane k hk).trans (plane i hi).symm
  constructor
  · have hpair := DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hj'
    linarith only [hpair,hs2]
  · exact shift_between (gram_bounds hs i j k) hs0 hs2
      (Frame3D.gram_height (p i) (p j) (p k) n (Sectors.unit_dot hs i)
        (Sectors.unit_dot hs j) (Sectors.unit_dot hs k) hn hj' hk')
end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.sharp_cos
#print axioms Thomson.Graph18.Joined.CorridorQ.sharp_face
