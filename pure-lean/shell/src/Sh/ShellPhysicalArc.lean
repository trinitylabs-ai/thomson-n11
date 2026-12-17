import ShellPhysical

/-! Move along a minimizing orbit geodesic and return to the original
labeling and orientation. The endpoint is at exactly the smaller
nearest-copy radius. No uniqueness of a minimizing pose is assumed. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 1800000

namespace Metric
def distance (x y : Configuration 11) : ℝ :=
  Real.sqrt (∑ i, Real.arccos (dot (x i) (y i)) ^ 2)

theorem distance_nonneg (x y : Configuration 11) : 0 ≤ distance x y :=
  Real.sqrt_nonneg _

theorem distance_sq (x y : Configuration 11) :
    distance x y ^ 2 = ∑ i, Real.arccos (dot (x i) (y i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private def lift3 (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x

private theorem norm_lift {x : Fin 3 → ℝ} (hx : ∑ k, x k ^ 2 = 1) : ‖lift3 x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [lift3, Real.norm_eq_abs, sq_abs, hx]

private theorem angle_lift {x y : Fin 3 → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (hy : ∑ k, y k ^ 2 = 1) :
    InnerProductGeometry.angle (lift3 x) (lift3 y) = Real.arccos (dot x y) := by
  rw [InnerProductGeometry.angle, norm_lift hx, norm_lift hy, one_mul, div_one]
  congr 1
  change dotProduct y (star x) = dot x y
  rw [dot_comm]
  simp [dotProduct,dot]

theorem triangle {x y z : Configuration 11}
    (hx : OnUnitSphere x) (hy : OnUnitSphere y) (hz : OnUnitSphere z) :
    distance x z ≤ distance x y + distance y z := by
  let a (i : Fin 11) := Real.arccos (dot (x i) (y i))
  let b (i : Fin 11) := Real.arccos (dot (y i) (z i))
  have h (i : Fin 11) : Real.arccos (dot (x i) (z i)) ≤ a i + b i := by
    unfold a b
    rw [← angle_lift (hx i) (hz i), ← angle_lift (hx i) (hy i), ← angle_lift (hy i) (hz i)]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  have hh : (∑ i, a i * b i) ≤ distance x y * distance y z := by
    apply le_of_sq_le_sq _ (mul_nonneg (distance_nonneg _ _) (distance_nonneg _ _))
    rw [mul_pow,distance_sq,distance_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  apply le_of_sq_le_sq _ (add_nonneg (distance_nonneg _ _) (distance_nonneg _ _))
  rw [distance_sq]
  calc
    _ ≤ ∑ i, (a i + b i)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Real.arccos_nonneg _) (h i) 2
    _ = (distance x y)^2 + 2 * (∑ i, a i * b i) + (distance y z)^2 := by
      simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, distance_sq, a, b]
    _ ≤ _ := by linarith only [hh]

theorem chord_le (x y : Configuration 11) (hx : OnUnitSphere x) (hy : OnUnitSphere y) :
    (∑ i, sqDistance (x i) (y i)) ≤ distance x y ^ 2 := by
  rw [distance_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  exact sqDistance_le_angle_sq _ _ (hx i) (hy i) _
    (Real.cos_arccos (dot_bounds (hx i) (hy i)).1 (dot_bounds (hx i) (hy i)).2).symm

theorem dist_pose (x : Configuration 11) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ) :
    distance (rotate B (x ∘ σ)) corrected ^ 2 = angleSqAtPose x σ B :=
  distance_sq _ _

theorem move_eq (x y : Configuration 11) (σ : Equiv.Perm (Fin 11))
    {B : Fin 3 → Fin 3 → ℝ} (hB : ColumnsOrthonormal B) :
    distance (rotate B (x ∘ σ)) (rotate B (y ∘ σ)) = distance x y := by
  unfold distance
  simp only [rotate, Function.comp_apply, dot, N11Shell.dot_lin B hB]
  exact congrArg Real.sqrt (Equiv.sum_comp σ (fun i => Real.arccos (dot (x i) (y i)) ^ 2))

theorem minimum_lower {p y : Configuration 11} {a r : ℝ}
    (hp : OnUnitSphere p) (hy : OnUnitSphere y)
    (h : sInf (orbitAngleSquares p) = r ^ 2) (ha : 0 ≤ a)
    (hd : distance p y ≤ r - a) :
    a ^ 2 ≤ sInf (orbitAngleSquares y) := by
  have hid : ColumnsOrthonormal (fun i j : Fin 3 => if i = j then 1 else 0) := by
    intro i j
    simp [eq_comm]
  have hne : (orbitAngleSquares y).Nonempty :=
    ⟨_, Set.mem_iUnion.mpr ⟨Equiv.refl _, _, hid, rfl⟩⟩
  apply le_csInf hne
  intro t ht
  obtain ⟨σ,B,hB,rfl⟩ := Set.mem_iUnion.mp ht
  have hb : ColumnsOrthonormal B := hB
  let x := rotate B (p ∘ σ)
  let z := rotate B (y ∘ σ)
  have hx : OnUnitSphere x := onUnitSphere_rotate B hb _ (fun i => hp (σ i))
  have hz : OnUnitSphere z := onUnitSphere_rotate B hb _ (fun i => hy (σ i))
  have hr : r ≤ distance x corrected := by
    apply le_of_sq_le_sq _ (distance_nonneg _ _)
    change r ^ 2 ≤ distance (rotate B (p ∘ σ)) corrected ^ 2
    rw [dist_pose]
    exact h.ge.trans (inf_le_pose p σ B hb)
  have hti := triangle hx hz corrected_unit
  have he : distance x z = distance p y := move_eq p y σ hb
  rw [← dist_pose]
  exact pow_le_pow_left₀ ha (by linarith only [hr,hti,he,hd] : a ≤ distance z corrected) 2

theorem inverse_frame {B : Fin 3 → Fin 3 → ℝ} (hB : ColumnsOrthonormal B)
    (x : Fin 3 → ℝ) : lin B (lin (fun i j => B j i) x) = x := by
  have hb : ColumnsOrthonormal (fun i j => B j i) := rows_to_cols _ hB
  funext i
  simp only [lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht (j : Fin 3) : (∑ k, B i k * (B j k * x j)) = (if i=j then 1 else 0) * x j := by
    have hrow : ∑ k, B i k * B j k = if i=j then 1 else 0 := hb i j
    rw [← hrow, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
  simp [ht]

end Metric

namespace Registered
open Metric
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def axis (i : Fin 11) (k : Fin 3) := (r / h.β i) * h.u i k

theorem axis_norm (i : Fin 11) (hi : h.β i ≠ 0) :
    (∑ k, h.axis i k ^ 2) = 1 := by
  simp only [axis, mul_pow, ← Finset.mul_sum, h.row_sq, div_pow]
  have hr := h.pos
  field_simp

theorem axis_orth (i : Fin 11) : dot (corrected i) (h.axis i) = 0 := by
  rw [dot_comm]
  unfold axis dot
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (h.tangent i)

/-- Point on the chosen ray, *before* undoing the pose. -/
def atRadius (a : ℝ) : Configuration 11 :=
  fun i => PairDot.rot (corrected i) (h.axis i) (a / r * h.β i)

theorem atRadius_unit (a : ℝ) : OnUnitSphere (h.atRadius a) := by
  intro i
  by_cases hi : h.β i = 0
  · simpa [atRadius,PairDot.rot,hi] using corrected_unit i
  exact PairDot.rot_unit (corrected_unit i) (h.axis_norm i hi) (h.axis_orth i) _

theorem atRadius_full : h.atRadius r = h.q := by
  funext i k
  rw [atRadius, PairDot.rot, div_self h.pos.ne', one_mul, h.reconstruct]
  by_cases hi : h.β i = 0
  · have hk : h.u i k ^ 2 ≤ h.β i ^ 2 / r ^ 2 :=
      (Finset.single_le_sum (fun l _ => sq_nonneg (h.u i l)) (Finset.mem_univ k)).trans_eq
        (h.row_sq i)
    have hu : h.u i k = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by simpa only [hi,zero_pow (by decide : 2≠0),zero_div] using hk)
        (sq_nonneg _))
    simp [hi,hu]
  rw [axis, Real.sinc_of_ne_zero hi]
  field_simp

theorem atRadius_dot (a b : ℝ) (i : Fin 11) :
    dot (h.atRadius a i) (h.atRadius b i) = Real.cos ((a-b)/r * h.β i) := by
  have hc : dot (corrected i) (corrected i) = 1 := by
    simpa only [dot,pow_two] using corrected_unit i
  by_cases hi : h.β i = 0
  · simpa [atRadius, PairDot.rot, dot, hi] using hc
  have hu : dot (h.axis i) (h.axis i) = 1 := by
    simpa only [dot,pow_two] using h.axis_norm i hi
  have he := PairDot.dot_rot (corrected i) (h.axis i) (corrected i) (h.axis i)
    (a/r*h.β i) (b/r*h.β i) 1
  have hao := (dot_comm (h.axis i) (corrected i)).trans (h.axis_orth i)
  simp only [PairDot.Fgen, mul_one,hc,hu,hao,h.axis_orth,zero_mul,add_zero,one_mul] at he
  rw [show (a-b)/r * h.β i = a/r*h.β i - b/r*h.β i by ring, Real.cos_sub]
  exact he

theorem arc_length {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ r) :
    distance (h.atRadius a) (h.atRadius b) = a-b := by
  have ht (i : Fin 11) : Real.arccos (dot (h.atRadius a i) (h.atRadius b i)) =
      (a-b)/r * h.β i := by
    have hr : 0 ≤ (a-b)/r := div_nonneg (sub_nonneg.mpr hab) h.pos.le
    have hd := (h.angle_bounds i).1
    have hi : (a-b)/r ≤ 1 := (div_le_one h.pos).mpr (by linarith only [hb,ha])
    rw [h.atRadius_dot]
    exact Real.arccos_cos (mul_nonneg hr hd) ((mul_le_of_le_one_left hd hi).trans
      ((h.angle_bounds i).2.trans (h.upper.trans (by linarith [Real.pi_gt_three]))))
  have hs : distance (h.atRadius a) (h.atRadius b) ^ 2 = (a-b)^2 := by
    rw [distance_sq]
    simp only [ht, mul_pow, ← Finset.mul_sum, h.angle_sum, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 h.pos.ne')]
  rw [← Real.sqrt_sq (distance_nonneg _ _), hs, Real.sqrt_sq (sub_nonneg.mpr hab)]

theorem atRadius_center : h.atRadius 0 = corrected := by
  funext i k
  simp [atRadius, PairDot.rot]

/-- This point is back in the original labeling and frame, for use in
the stationary energy transfer. -/
def endpoint (a : ℝ) : Configuration 11 :=
  rotate (fun i j => h.B j i) (h.atRadius a ∘ h.σ.symm)

theorem endpoint_unit (a : ℝ) : OnUnitSphere (h.endpoint a) :=
  onUnitSphere_rotate _ (rows_to_cols _ h.orth) _ (fun i => h.atRadius_unit a (h.σ.symm i))

theorem endpoint_pose (a : ℝ) : rotate h.B (h.endpoint a ∘ h.σ) = h.atRadius a := by
  funext i
  simp only [endpoint, rotate, Function.comp_apply, Equiv.symm_apply_apply, inverse_frame h.orth]

theorem endpoint_radius {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    distance p (h.endpoint a) = r-a ∧ sInf (orbitAngleSquares (h.endpoint a)) = a^2 := by
  have hd : distance p (h.endpoint a) = r-a := by
    rw [← move_eq p _ h.σ h.orth, h.endpoint_pose]
    change distance h.q _ = _
    rw [← h.atRadius_full]
    exact h.arc_length ha har le_rfl
  refine ⟨hd, le_antisymm ?_
    (minimum_lower h.sphere (h.endpoint_unit a) h.radius ha hd.le)⟩
  refine (inf_le_pose _ h.σ h.B h.orth).trans_eq ?_
  rw [← dist_pose, h.endpoint_pose]
  have he := h.arc_length (b:=0) le_rfl ha har
  rw [h.atRadius_center, sub_zero] at he
  rw [he]

end Registered

theorem arc_to_lower {p : Configuration 11} {a r : ℝ} (hp : OnUnitSphere p)
    (ha : 0 < a) (har : a ≤ r) (hr : r ≤ 37/50)
    (h : sInf (orbitAngleSquares p) = r^2) :
    ∃ y, OnUnitSphere y ∧ sInf (orbitAngleSquares y) = a^2 ∧
      (∑ i, sqDistance (p i) (y i)) ≤ (r-a)^2 := by
  obtain ⟨pose⟩ := registration hp (ha.trans_le har) hr h
  obtain ⟨hd,he⟩ := pose.endpoint_radius ha.le har
  refine ⟨pose.endpoint a, pose.endpoint_unit a, he, ?_⟩
  rw [← hd]
  exact Metric.chord_le _ _ hp (pose.endpoint_unit a)

theorem arc_interval {p : Configuration 11} {a b : ℝ} (hp : OnUnitSphere p)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 37/50)
    (hl : a^2 ≤ sInf (orbitAngleSquares p)) (hu : sInf (orbitAngleSquares p) ≤ b^2) :
    ∃ y, OnUnitSphere y ∧ sInf (orbitAngleSquares y) = a^2 ∧
      (∑ i, sqDistance (p i) (y i)) ≤ (b-a)^2 := by
  obtain ⟨r,hr,hb',⟨pose⟩⟩ := registration_interval hp ha hb hl hu (ha.le.trans hab)
  obtain ⟨y, hy, he, hd⟩ := arc_to_lower hp ha hr (hb'.trans hb) pose.radius
  exact ⟨y,hy,he,hd.trans (pow_le_pow_left₀ (sub_nonneg.mpr hr) (sub_le_sub_right hb' a) 2)⟩

theorem bridge_arc {p : Configuration 11} (hp : OnUnitSphere p)
    (hl : (14630727/20000000 : ℝ)^2 ≤ sInf (orbitAngleSquares p))
    (hu : sInf (orbitAngleSquares p) ≤ (1170599/1600000 : ℝ)^2) :
    ∃ y, OnUnitSphere y ∧ sInf (orbitAngleSquares y) = (14630727/20000000 : ℝ)^2 ∧
      (∑ i, sqDistance (p i) (y i)) ≤ (3521/40000000 : ℝ)^2 := by
  have hx : (3521/40000000 : ℝ) = 1170599/1600000 - 14630727/20000000 := by norm_num
  rw [hx]
  exact arc_interval hp (by norm_num) (by norm_num) (by norm_num) hl hu
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.endpoint_radius
#print axioms Thomson.DelaunayHandoff.ShellPhysical.bridge_arc
