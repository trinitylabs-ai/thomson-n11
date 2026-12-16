import Fan
namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Graph18 Thomson.Sectors Real
noncomputable section
set_option maxHeartbeats 1800000

private theorem one_side {x r H : ℝ} (hp : 0 < H) (hH : H < 1)
    (hl : 2*H-1 ≤ x) (hu : x ≤ 5667263/10000000) (hr : 0 < r) (hx : r^2=1-x^2) :
    H*(1-x)^2 ≤ (1-H)*r^2 ∧ 525/1000*r ≤ 1-x := by
  have h1 : 0 ≤ 1-x := by linarith only [hu]
  refine ⟨?_,?_⟩
  · rw [hx];linear_combination (1-x)*hl
  · apply le_of_sq_le_sq _ h1
    rw [mul_pow,hx]
    have bound : 0 ≤ (1-x) - (525/1000:ℝ)^2*(1+x) := by linarith only [hu]
    linarith only [mul_nonneg h1 bound]

/-- Algebraic form of the lower bound on cos of a physical corner.
The last error is a square, so no local symmetry of the arms is required. -/
theorem corner_cos_lower {x y z : ℝ}
    (hx : 2*h18-1 ≤ x) (hy : 2*h18-1 ≤ y) (hx' : x ≤ 5667263/10000000)
    (hy' : y ≤ 5667263/10000000) (hg : 0 ≤ shifted h18 x y z) :
    -652/1000 ≤ (z-x*y)/(√(1-x^2)*√(1-y^2)) := by
  have hp : 0 < h18 := by norm_num [h18]
  have ht : h18 < 1 := by norm_num [h18]
  have hm : 0 < 1-h18 := sub_pos.mpr ht
  have hx0 : 0 < 1-x^2 := by nlinarith only [hx,hx',hp]
  have hy0 : 0 < 1-y^2 := by nlinarith only [hy,hy',hp]
  let r := √(1-x^2)
  let s := √(1-y^2)
  have rx : r^2 = 1-x^2 := Real.sq_sqrt hx0.le
  have sy : s^2 = 1-y^2 := Real.sq_sqrt hy0.le
  have hr : 0 < r := Real.sqrt_pos.mpr hx0
  have hs : 0 < s := Real.sqrt_pos.mpr hy0
  obtain ⟨r1,r2⟩ := one_side hp ht hx hx' hr rx
  obtain ⟨s1,s2⟩ := one_side hp ht hy hy' hs sy
  have n : 0 ≤ (1-h18)*r*s - h18*(1-x)*(1-y) := by
    apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow]
    have q := mul_le_mul r1 s1 (by positivity) (by positivity)
    linear_combination q
  have identity : ((1-h18)*r*s - h18*(1-x)*(1-y))^2 -
      ((1-h18)*(z-x*y) - h18*(1-x)*(1-y))^2 =
      (1-h18)*shifted h18 x y z +
        h18*(1-h18)*(r*(1-y)-s*(1-x))^2 := by
    unfold shifted
    linear_combination
      ((1-h18)^2*s^2-h18*(1-h18)*(1-y)^2)*rx +
      ((1-h18)^2*(1-x^2)-h18*(1-h18)*(1-x)^2)*sy
  have q : ((1-h18)*(z-x*y) - h18*(1-x)*(1-y))^2 ≤
      ((1-h18)*r*s - h18*(1-x)*(1-y))^2 :=
    sub_nonneg.mp (by rw [identity]; positivity)
  have q' : -((1-h18)*(z-x*y) - h18*(1-x)*(1-y)) ≤
      (1-h18)*r*s - h18*(1-x)*(1-y) :=
    le_of_sq_le_sq (by rw [neg_sq];exact q) n
  have cut := mul_le_mul r2 s2 (by positivity) (by linarith only [hx'])
  have qt : (348/1000)*(1-h18) ≤ 2*h18*(525/1000)^2 := by norm_num [h18]
  apply (le_div_iff₀ (mul_pos hr hs)).mpr
  apply le_of_mul_le_mul_left _ hm
  linarith only [q',mul_le_mul_of_nonneg_left cut hp.le,
    mul_le_mul_of_nonneg_right qt (mul_pos hr hs).le]

variable {p : Configuration 11} {fs : List Face} {a b c d : Idx}

def uθ := arccos (-652/1000)

theorem tri.upper (e : tri fs c a b) (hp : physical p fs) :
    ang p c a b ≤ uθ := by
  obtain ⟨ca,cb,ab,-⟩ := e.info hp
  obtain ⟨f,hf,hc,ha,hb,-⟩ := e
  obtain ⟨h1,hg⟩ := face_bounds hp hf hc ha hb
  exact Real.arccos_le_arccos (corner_cos_lower h1 (face_bounds hp hf hc hb ha).1 ca.2 cb.2 hg)

private theorem rim_angle {t : ℝ} (h : 2*π-2*uθ ≤ Real.arccos t) :
    t ≤ 2*(-652/1000)^2 - 1 := by
  have lt : uθ < π := Real.arccos_lt_pi.mpr (by norm_num)
  have t1 : t < 1 := Real.arccos_pos.mp (by linarith only [lt,h])
  by_cases hl : -1 ≤ t
  · have a := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith only [lt] : 0 ≤ 2*π-2*uθ) (Real.arccos_le_pi t) h
    rw [Real.cos_arccos hl t1.le,Real.cos_two_pi_sub,Real.cos_two_mul,
      uθ,Real.cos_arccos (by norm_num) (by norm_num)] at a
    exact a
  · linarith only [hl]

theorem rim_dot {x y z : ℝ} (hxl : -1/4 < x) (hyl : -1/4 < y)
    (hxu : x ≤ 5667263/10000000) (hyu : y ≤ 5667263/10000000)
    (h : 2*π-2*uθ ≤ arccos ((z-x*y)/(√(1-x^2)*√(1-y^2)))) :
    z ≤ 22/100 := by
  let m : ℝ := 5667263/10000000
  have sx : x^2 ≤ m^2 := by unfold m;nlinarith
  have sy : y^2 ≤ m^2 := by unfold m;nlinarith
  have sm : 0 < 1-m^2 := by norm_num [m]
  have ss : 1-m^2 ≤ √(1-x^2)*√(1-y^2) := by
    have cut := mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left sx 1))
      (Real.sqrt_le_sqrt (sub_le_sub_left sy 1)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt sm.le] at cut
  have a := (div_le_iff₀ (sm.trans_le ss)).mp (rim_angle h)
  unfold m at sx sy ss
  linarith only [sx,sy,ss,a,sq_nonneg (x-y)]

theorem trivalent_dot (hp : physical p fs)
    (e₁ : tri fs c a b) (e₂ : tri fs c a d) (e₃ : tri fs c b d)
    (h : ang p c a b + ang p c a d + ang p c b d = 2*π) :
    dot (p a) (p b) ≤ 22/100 := by
  obtain ⟨ca,cb,-⟩ := e₁.info hp
  apply rim_dot ca.1 cb.1 ca.2 cb.2
  change 2*π-2*uθ ≤ ang p c a b
  linarith only [e₂.upper hp,e₃.upper hp,h]
end
end Thomson.G260
#print axioms Thomson.G260.trivalent_dot
