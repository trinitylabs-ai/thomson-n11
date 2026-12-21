import Precise725

/- Propagate two signed dot lower bounds through a common pole.
   A shifted step uses a supporting triangle. A regular step uses any triple.
   The witness is a pair of positive integer weights. -/
namespace Thomson.Graph18.Joined.CorridorQ
open Thomson.DelaunayHandoff ThreePhysicalGraphs
set_option maxHeartbeats 4200000
set_option maxRecDepth 13000

theorem binary {m n d : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hd : d^2 ≤ m*n) (a b : ℝ) :
    0 ≤ a^2*m+2*a*b*d+b^2*n := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,zero_mul] at hd
    have hz : d=0 := by nlinarith only [hd]
    rw [← h,hz]
    simpa using mul_nonneg (sq_nonneg b) hn
  apply nonneg_of_mul_nonneg_left _ h
  have hr := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hd)
  linarith only [hr,sq_nonneg (a*m+b*d)]

structure Triple (s x y z : ℝ) : Prop where
  scale : 0 < s
  one : x^2 ≤ s^2
  two : y^2 ≤ s^2
  det : (s*z-x*y)^2 ≤ (s^2-x^2)*(s^2-y^2)

theorem Triple.budget {s x y z : ℝ} (h : Triple s x y z) (a b : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*s^2+2*a*b*s*z := by
  have t := binary (sub_nonneg.mpr h.one) (sub_nonneg.mpr h.two) h.det a b
  linarith only [t]

theorem triple_scale {s x y z : ℝ} (h : Triple s x y z)
    (w : ℝ) (hw : 0 < w) : Triple (w*s) (w*x) (w*y) (w*z) := by
  refine ⟨mul_pos hw h.scale, ?_, ?_, ?_⟩
  · rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left h.one (sq_nonneg _)
  · rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left h.two (sq_nonneg _)
  have t := mul_le_mul_of_nonneg_left h.det (show 0 ≤ w^4 by positivity)
  linarith only [t]

theorem triple_signed {s x y z : ℝ} (h : Triple s x y z)
    {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) : Triple s (u*x) (v*y) (u*v*z) := by
  refine ⟨h.scale,?_,?_,?_⟩
  · simpa only [mul_pow,hu,one_mul] using (show (u*x)^2 ≤ s^2 by simp [mul_pow,hu,h.one])
  · simpa only [mul_pow,hv,one_mul] using (show (v*y)^2 ≤ s^2 by simp [mul_pow,hv,h.two])
  rw [show s*(u*v*z)-u*x*(v*y)=u*v*(s*z-x*y) by ring,
    mul_pow,mul_pow,mul_pow,mul_pow,hu,hv,one_mul,one_mul,one_mul]
  simpa only [one_mul] using h.det

theorem triple_of_shift {x y z h : ℝ} (h0 : h < 1)
    (lx : 2*h-1 ≤ x) (ux : x ≤ 1) (ly : 2*h-1 ≤ y) (uy : y ≤ 1)
    (det : 0 ≤ shifted h x y z) :
    Triple (1-h) (x-h) (y-h) (z-h) := by
  have hs : 0 < 1-h := sub_pos.mpr h0
  refine ⟨hs,?_,?_,?_⟩
  · exact sq_le_sq' (by linarith only [lx]) (by linarith only [ux])
  · exact sq_le_sq' (by linarith only [ly]) (by linarith only [uy])
  have mul := mul_nonneg hs.le det
  unfold shifted at mul
  linarith only [mul]

def scaleN : ℤ := 4722366482869645213696000000000000000000
def shiftN (f : Bool) : ℤ := if f then 1830032581774994518410000000000000000000 else 0
noncomputable def coord (f : Bool) : ℝ := if f then 1830032581774994518410/4722366482869645213696 else 0

theorem coord_shift (f : Bool) : (shiftN f : ℝ) = (scaleN:ℝ)*coord f := by
  cases f <;> norm_num [shiftN,scaleN,coord]
def validCorner (t : Face) (a : Fin 11) : Prop :=
  a=t.1 ∨ a=t.2.1 ∨ a=t.2.2
instance (t : Face) (a : Fin 11) : Decidable (validCorner t a) := by
  unfold validCorner;infer_instance

theorem atSites {fs : List Face} {p : Configuration 11} (hp : physical p fs)
    (i j k : Fin 11) (f : Bool)
    (face : f = true → ∃ t ∈ fs, validCorner t i ∧ validCorner t j ∧ validCorner t k) :
    Triple ((scaleN:ℝ)-shiftN f) ((scaleN:ℝ)*dot (p i) (p j)-shiftN f)
      ((scaleN:ℝ)*dot (p i) (p k)-shiftN f) ((scaleN:ℝ)*dot (p j) (p k)-shiftN f) := by
  have ax := Thomson.dot_bounds (hp.1 i) (hp.1 j)
  have ay := Thomson.dot_bounds (hp.1 i) (hp.1 k)
  have h : Triple (1-coord f) (dot (p i) (p j)-coord f)
      (dot (p i) (p k)-coord f) (dot (p j) (p k)-coord f) := by
    cases f
    · apply triple_of_shift (by norm_num [coord]) _ ax.2 _ ay.2 (gram_bounds hp.1 i j k)
      · simpa [coord] using ax.1
      · simpa [coord] using ay.1
    · obtain ⟨t,ht,hi,hj,hk⟩ := face rfl
      have a := sharp_face hp ht hi hj hk
      have b := (sharp_face hp ht hi hk hj).1
      exact triple_of_shift (by norm_num [coord])
        (by norm_num [coord];linarith only [a.1]) ax.2
        (by norm_num [coord];linarith only [b]) ay.2 a.2
  have eq := triple_scale h scaleN (by norm_num [scaleN])
  simpa only [coord_shift,mul_sub,mul_one] using eq

def checkWeights (s l r t a b : ℤ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 0 ≤ a*l+b*r ∧
    (a^2+b^2)*s^2 + 2*a*b*s*t ≤ (a*l+b*r)^2)

theorem propagate {s l r t a b : ℤ} (h : checkWeights s l r t a b = true)
    {x y z : ℝ} (hT : Triple s x y z) (hx : (l:ℝ) ≤ x) (hy : (r:ℝ) ≤ y) : (t:ℝ) ≤ z := by
  simp only [checkWeights,decide_eq_true_eq] at h
  have a0 : (0:ℝ) < a := by exact_mod_cast h.1
  have b0 : (0:ℝ) < b := by exact_mod_cast h.2.1
  have g : (0:ℝ) ≤ (a:ℝ)*l+(b:ℝ)*r := by exact_mod_cast h.2.2.1
  have e : ((a:ℝ)^2+(b:ℝ)^2)*(s:ℝ)^2+2*a*b*s*t ≤ ((a:ℝ)*l+(b:ℝ)*r)^2 := by
    exact_mod_cast h.2.2.2
  have g' := pow_le_pow_left₀ g (add_le_add (mul_le_mul_of_nonneg_left hx a0.le)
    (mul_le_mul_of_nonneg_left hy b0.le)) 2
  have pos := hT.scale
  exact le_of_mul_le_mul_left
    (le_of_add_le_add_left (e.trans (g'.trans (hT.budget a b))))
    (by positivity)

end Thomson.Graph18.Joined.CorridorQ
#print axioms Thomson.Graph18.Joined.CorridorQ.atSites
#print axioms Thomson.Graph18.Joined.CorridorQ.propagate
