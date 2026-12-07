import N11ChartData

namespace ThomsonN11ChartAdmissibility
open ThomsonN11ChartData ThomsonNormalizedSphereChart
noncomputable section
set_option maxHeartbeats 8000000

def reference (i : Fin 11) : Point := ThomsonNormalizedSphereChart.normalize (hint i)

theorem hint_squared_norm_lower (i : Fin 11) :
    (999/1000 : ℝ)^2 ≤ dot (hint i) (hint i) := by
  fin_cases i <;> norm_num [hint, dot, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem raw_hint_dot_upper (i j : Fin 11) (hne : i ≠ j) :
    dot (hint i) (hint j) ≤ (523/1000 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hint, dot, Fin.sum_univ_succ, Matrix.cons_val_two] at *

theorem reference_unit (i : Fin 11) : dot (reference i) (reference i)=1 :=
  normalize_unit (hint i) (hint_norm_positive i)

lemma unit_coordinate_abs (p : Point) (hp : dot p p=1) (k : Fin 3) : |p k| ≤ 1 := by
  have hs : (p k)^2 ≤ sqNorm p :=
    Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ k)
  rw [sqNorm_eq_dot, hp] at hs
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma sqrt_lower_of_squared_norm (p : Point)
    (hp : (999/1000 : ℝ)^2 ≤ dot p p) : (999/1000 : ℝ) ≤ Real.sqrt (dot p p) := by
  have hn : 0 ≤ dot p p := by nlinarith
  have hs := Real.sq_sqrt hn
  have hnonneg := Real.sqrt_nonneg (dot p p)
  nlinarith

theorem reference_dot_upper (i j : Fin 11) (hne : i ≠ j) :
    dot (reference i) (reference j) ≤ (21/40 : ℝ) := by
  have ha := sqrt_lower_of_squared_norm (hint i) (hint_squared_norm_lower i)
  have hb := sqrt_lower_of_squared_norm (hint j) (hint_squared_norm_lower j)
  have hapos : 0 < Real.sqrt (dot (hint i) (hint i)) := by linarith
  have hbpos : 0 < Real.sqrt (dot (hint j) (hint j)) := by linarith
  have hdenpos := mul_pos hapos hbpos
  have hden := mul_le_mul ha hb (by norm_num : (0 : ℝ) ≤ 999/1000) hapos.le
  have heq : dot (reference i) (reference j)=dot (hint i) (hint j)/
      (Real.sqrt (dot (hint i) (hint i))*Real.sqrt (dot (hint j) (hint j))) := by
    simp only [reference, ThomsonNormalizedSphereChart.normalize, dot_smul_left, dot_smul_right]
    field_simp [hapos.ne', hbpos.ne'] <;> ring
  rw [heq, div_le_iff₀ hdenpos]
  have hraw := raw_hint_dot_upper i j hne
  nlinarith

theorem center_small_budget (j : Fin 19) : |center j|+radius < (1/500 : ℝ) := by
  fin_cases j <;> norm_num [center, radius]

theorem cube_coordinate_small (z : Parameters) (hz : InCube z) (j : Fin 19) :
    |z j| < (1/500 : ℝ) := by
  have ht : |z j| ≤ |z j-center j|+|center j| := by
    calc
      |z j|=|(z j-center j)+center j| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hb := center_small_budget j
  have hd := hz j
  linarith

lemma small_square (a : ℝ) (ha : |a| ≤ (1/500 : ℝ)) : a^2 ≤ (1/250000 : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hp := mul_nonneg (show 0 ≤ (1/500 : ℝ)-a by linarith)
    (show 0 ≤ (1/500 : ℝ)+a by linarith)
  nlinarith

lemma radial_loss (a b : ℝ) (ha : |a| ≤ (1/500 : ℝ)) (hb : |b| ≤ (1/500 : ℝ)) :
    0 ≤ 1-Real.sqrt (1-a^2-b^2) ∧ 1-Real.sqrt (1-a^2-b^2) ≤ a^2+b^2 := by
  have ha2 := small_square a ha
  have hb2 := small_square b hb
  have hn : 0 ≤ 1-a^2-b^2 := by nlinarith
  have hs := Real.sq_sqrt hn
  have hr := Real.sqrt_nonneg (1-a^2-b^2)
  have hle : Real.sqrt (1-a^2-b^2) ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hl : 0 ≤ 1-Real.sqrt (1-a^2-b^2) := by linarith
  refine ⟨hl, ?_⟩
  have hp := mul_nonneg hr hl
  nlinarith

lemma abs_mul_le_of_unit (a b A : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ 1) : |a*b| ≤ A := by
  calc
    |a*b|=|a| * |b| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    _ ≤ A := by simpa using ha

lemma chart_displacement (b t s : Point)
    (hb : ∀ k, |b k| ≤ 1) (ht : ∀ k, |t k| ≤ 1) (hs : ∀ k, |s k| ≤ 1)
    (z : Params) (ha : |z 0| ≤ (1/500 : ℝ)) (hc : |z 1| ≤ (1/500 : ℝ)) (k : Fin 3) :
    |chart b t s z k-b k| < (1/200 : ℝ) := by
  have hl := radial_loss (z 0) (z 1) ha hc
  have hrad : |Real.sqrt (radicand z)-1| ≤ (z 0)^2+(z 1)^2 := by
    rw [abs_of_nonpos]
    · simpa only [radicand, neg_sub] using hl.2
    · change Real.sqrt (1-(z 0)^2-(z 1)^2)-1 ≤ 0
      linarith [hl.1]
  have h0 := abs_mul_le_of_unit (Real.sqrt (radicand z)-1) (b k) _ hrad (hb k)
  have h1 := abs_mul_le_of_unit (z 0) (t k) _ ha (ht k)
  have h2 := abs_mul_le_of_unit (z 1) (s k) _ hc (hs k)
  have heq : chart b t s z k-b k=
      ((Real.sqrt (radicand z)-1)*b k+z 0*t k)+z 1*s k := by
    simp only [chart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have ht1 := abs_add_le ((Real.sqrt (radicand z)-1)*b k+z 0*t k) (z 1*s k)
  have ht2 := abs_add_le ((Real.sqrt (radicand z)-1)*b k) (z 0*t k)
  have ha2 := small_square (z 0) ha
  have hc2 := small_square (z 1) hc
  linarith

lemma meridian_displacement (b : Point) (hb : dot b b=1) (hy : b 1=0)
    (a : ℝ) (ha : |a| ≤ (1/500 : ℝ)) (k : Fin 3) :
    |meridianChart b a k-b k| < (1/200 : ℝ) := by
  have ht := meridian_tangent_unit b hb hy
  have h := chart_displacement b (meridianTangent b) 0
    (unit_coordinate_abs b hb) (unit_coordinate_abs _ ht)
    (by intro j; norm_num) ![a, 0] (by simpa using ha) (by norm_num) k
  simpa [chart, radicand, meridianChart] using h

theorem site_displacement (z : Parameters) (hz : InCube z) (i : Fin 9) (k : Fin 3) :
    |chart (base i) (tangent i) (second i) (siteParams z i) k-base i k| < (1/200 : ℝ) := by
  apply chart_displacement _ _ _
    (unit_coordinate_abs _ (actual_frames i).base_unit)
    (unit_coordinate_abs _ (actual_frames i).tangent_unit)
    (unit_coordinate_abs _ (actual_frames i).second_unit)
  · rw [(siteParams_cursor z i).1]
    exact (cube_coordinate_small z hz _).le
  · rw [(siteParams_cursor z i).2]
    exact (cube_coordinate_small z hz _).le

theorem reference_north : reference 0=north := by
  ext k
  fin_cases k <;> norm_num [reference, ThomsonNormalizedSphereChart.normalize,
    hint, dot, north, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem configuration_displacement (z : Parameters) (hz : InCube z) (i : Fin 11) (k : Fin 3) :
    |configuration z i k-reference i k| < (1/200 : ℝ) := by
  fin_cases i
  · change |north k-reference 0 k| < (1/200 : ℝ)
    rw [reference_north]
    norm_num
  · change |meridianChart meridianBase (z 0) k-meridianBase k| < (1/200 : ℝ)
    exact meridian_displacement meridianBase meridian_base_unit meridian_base_y
      (z 0) (cube_coordinate_small z hz 0).le k
  · exact site_displacement z hz 0 k
  · exact site_displacement z hz 1 k
  · exact site_displacement z hz 2 k
  · exact site_displacement z hz 3 k
  · exact site_displacement z hz 4 k
  · exact site_displacement z hz 5 k
  · exact site_displacement z hz 6 k
  · exact site_displacement z hz 7 k
  · exact site_displacement z hz 8 k

lemma dot_abs_bound (p q : Point) (A B : ℝ) (hA : 0 ≤ A)
    (hp : ∀ k, |p k| ≤ A) (hq : ∀ k, |q k| ≤ B) : |dot p q| ≤ 3*A*B := by
  calc
    |dot p q| ≤ ∑ k : Fin 3, |p k*q k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, A*B := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (hp k) (hq k) (abs_nonneg _) hA
    _=3*A*B := by simp; ring

lemma dot_perturbation (p q b c : Point) :
    dot p q=dot b c+dot (p-b) q+dot b (q-c) := by
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.sub_apply]
  ring

theorem configuration_dot_upper (z : Parameters) (hz : InCube z) (i j : Fin 11) (hne : i ≠ j) :
    dot (configuration z i) (configuration z j) ≤ (111/200 : ℝ) := by
  have hu : ∀ l : Fin 11, dot (configuration z l) (configuration z l)=1 := by
    intro l
    have h := configuration_onUnitSphere z hz l
    simpa only [dot, pow_two] using h
  have h1 := dot_abs_bound (configuration z i-reference i) (configuration z j)
    (1/200) 1 (by norm_num)
    (fun k => (configuration_displacement z hz i k).le)
    (unit_coordinate_abs _ (hu j))
  have h2 := dot_abs_bound (reference i) (configuration z j-reference j)
    1 (1/200) (by norm_num) (unit_coordinate_abs _ (reference_unit i))
    (fun k => (configuration_displacement z hz j k).le)
  have he := dot_perturbation (configuration z i) (configuration z j) (reference i) (reference j)
  have hb := reference_dot_upper i j hne
  have hl1 := le_abs_self (dot (configuration z i-reference i) (configuration z j))
  have hl2 := le_abs_self (dot (reference i) (configuration z j-reference j))
  linarith

lemma sqDistance_algebra (p q : Point) :
    Thomson.sqDistance p q=sqNorm p+sqNorm q-2*dot p q := by
  simp only [Thomson.sqDistance, sqNorm, dot, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

theorem configuration_squaredDistance_lower (z : Parameters) (hz : InCube z)
    (i j : Fin 11) (hne : i ≠ j) :
    (89/100 : ℝ) ≤ Thomson.sqDistance (configuration z i) (configuration z j) := by
  have hi : sqNorm (configuration z i)=1 := configuration_onUnitSphere z hz i
  have hj : sqNorm (configuration z j)=1 := configuration_onUnitSphere z hz j
  have hd := configuration_dot_upper z hz i j hne
  rw [sqDistance_algebra, hi, hj]
  linarith

theorem configuration_noCollisions (z : Parameters) (hz : InCube z) :
    Thomson.NoCollisions (configuration z) := by
  intro i j hne heq
  have h := configuration_squaredDistance_lower z hz i j hne
  have hzero : Thomson.sqDistance (configuration z i) (configuration z j)=0 := by
    rw [heq]
    simp [Thomson.sqDistance]
  rw [hzero] at h
  norm_num at h

theorem full_cube_admissible (z : Parameters) (hz : InCube z) :
    Thomson.OnUnitSphere (configuration z) ∧ Thomson.NoCollisions (configuration z) :=
  ⟨configuration_onUnitSphere z hz, configuration_noCollisions z hz⟩

theorem actual_center_admissible :
    Thomson.OnUnitSphere (configuration center) ∧ Thomson.NoCollisions (configuration center) :=
  full_cube_admissible center center_mem_cube

end
end ThomsonN11ChartAdmissibility

#print axioms ThomsonN11ChartAdmissibility.raw_hint_dot_upper
#print axioms ThomsonN11ChartAdmissibility.reference_dot_upper
#print axioms ThomsonN11ChartAdmissibility.configuration_displacement
#print axioms ThomsonN11ChartAdmissibility.configuration_squaredDistance_lower
#print axioms ThomsonN11ChartAdmissibility.configuration_noCollisions
#print axioms ThomsonN11ChartAdmissibility.full_cube_admissible
#print axioms ThomsonN11ChartAdmissibility.actual_center_admissible
#check ThomsonN11ChartAdmissibility.configuration_squaredDistance_lower
#check ThomsonN11ChartAdmissibility.full_cube_admissible
