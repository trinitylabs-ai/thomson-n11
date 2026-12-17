import RootShellCover

set_option maxHeartbeats 1600000

/-!
The exact quotient-shell input. No pose, tangent frame or closest-copy
assignment is assumed. We reconstruct all rows at once at an attained metric
minimum. The radius is strictly positive, but individual angles may vanish.
-/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section

/-- We use one common permutation and orthogonal frame on the eleven rows. -/
structure Registered (p : Configuration 11) (r : ℝ) where
  σ : Equiv.Perm (Fin 11)
  B : Fin 3 → Fin 3 → ℝ
  sphere : OnUnitSphere p
  orth : ColumnsOrthonormal B
  pos : 0 < r
  upper : r ≤ 37 / 50
  radius : sInf (orbitAngleSquares p) = r ^ 2
  attained : angleSqAtPose p σ B = r ^ 2

theorem orbit_bdd (p : Configuration 11) : BddBelow (orbitAngleSquares p) := by
  refine ⟨0, ?_⟩
  rintro t ht
  obtain ⟨σ,B,_,rfl⟩ := Set.mem_iUnion.mp ht
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem inf_le_pose (p : Configuration 11) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ) (hB : ColumnsOrthonormal B) :
    sInf (orbitAngleSquares p) ≤ angleSqAtPose p σ B :=
  csInf_le (orbit_bdd p) (Set.mem_iUnion.mpr ⟨σ,B,hB,rfl⟩)

/-- Attainment at the exact radius follows from the signed-angle registration
in ArchiveRoot. The absolute angle of each registered row is at most 0.74
so passing to principal angles is exact. -/
theorem registration {p : Configuration 11} {r : ℝ} (hp : OnUnitSphere p)
    (hr : 0 < r) (hu : r ≤ 37/50) (h : sInf (orbitAngleSquares p) = r ^ 2) :
    Nonempty (Registered p r) := by
  obtain ⟨σ, B, γ, hB, hγ, hsum⟩ := registeredAngle_of_inf hp h.le
  refine ⟨⟨σ,B,hp,hB,hr,hu,h,le_antisymm ?_ (h ▸ inf_le_pose p σ B hB)⟩⟩
  apply le_trans _ hsum
  apply Finset.sum_le_sum
  intro i hi
  have hi' : (γ i) ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (γ j)) hi).trans hsum
  have hb : |γ i| ≤ Real.pi := by
    have hsmall := le_of_sq_le_sq ((sq_abs (γ i)).trans_le hi') hr.le
    linarith [Real.pi_gt_three]
  rw [hγ, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hb, sq_abs]

/-- Every closed positive sub-band has a registered witness at the exact
distance, including shared endpoints and ties between copies. -/
theorem registration_interval {p : Configuration 11} {a b : ℝ} (hp : OnUnitSphere p)
    (ha : 0 < a) (hb : b ≤ 37 / 50) (hl : a ^ 2 ≤ sInf (orbitAngleSquares p))
    (hh : sInf (orbitAngleSquares p) ≤ b ^ 2) (hb0 : 0 ≤ b) :
    ∃ r, a ≤ r ∧ r ≤ b ∧ Nonempty (Registered p r) := by
  let r := Real.sqrt (sInf (orbitAngleSquares p))
  have h : sInf (orbitAngleSquares p) = r ^ 2 :=
    (Real.sq_sqrt ((sq_nonneg a).trans hl)).symm
  have hr : a ≤ r := le_of_sq_le_sq (hl.trans_eq h) (Real.sqrt_nonneg _)
  have hr' : r ≤ b := le_of_sq_le_sq (h.symm.trans_le hh) hb0
  exact ⟨r, hr, hr', registration hp (ha.trans_le hr) (hr'.trans hb) h⟩

theorem sinc_pos {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 37/50) : 0 < Real.sinc b := by
  rcases hb.eq_or_lt with hz | hp
  · simp [← hz]
  rw [Real.sinc_of_ne_zero hp.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])) hp

theorem angle_sinc (b : ℝ) : b * Real.sinc b = Real.sin b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.sinc_of_ne_zero hb, mul_div_cancel₀ _ hb]

/-- Tangent direction normalized by the common shell radius. -/
def direction (q c : Fin 3 → ℝ) (r b : ℝ) (k : Fin 3) : ℝ :=
  (q k - Real.cos b * c k) / (r * Real.sinc b)

theorem direction_tangent {q c : Fin 3 → ℝ} {r b : ℝ}
    (hc : ∑ k, c k ^ 2 = 1) (hd : dot q c = Real.cos b) :
    dot (direction q c r b) c = 0 := by
  unfold dot direction
  simp_rw [div_mul_eq_mul_div, sub_mul, mul_assoc (Real.cos b), ← pow_two]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
  unfold dot at hd
  rw [hd, mul_one, sub_self, zero_div]

theorem direction_reconstruct {q c : Fin 3 → ℝ} {r b : ℝ}
    (hr : 0 < r) (hs : 0 < Real.sinc b) (k : Fin 3) :
    q k = Real.cos b * c k + (r * Real.sinc b) * direction q c r b k := by
  unfold direction
  rw [mul_div_cancel₀ _ (mul_pos hr hs).ne']
  ring

theorem direction_norm {q c : Fin 3 → ℝ} {r b : ℝ}
    (hc : ∑ k, c k ^ 2 = 1) (hq : ∑ k, q k ^ 2 = 1)
    (hd : dot q c = Real.cos b) (hr : 0 < r) (hs : 0 < Real.sinc b) :
    (∑ k, (direction q c r b k) ^ 2) = b ^ 2 / r ^ 2 := by
  have hsum : (∑ k, (q k - Real.cos b * c k) ^ 2) = (Real.sin b) ^ 2 := by
    simp only [dot,Fin.sum_univ_three] at hd hc hq ⊢
    linear_combination hq + (Real.cos b)^2 * hc - 2 * Real.cos b * hd - Real.sin_sq_add_cos_sq b
  simp only [direction, div_pow]
  rw [← Finset.sum_div, hsum, ← angle_sinc]
  field_simp

namespace Registered
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def q : Configuration 11 := rotate h.B (p ∘ h.σ)
def β (i : Fin 11) : ℝ := Real.arccos (dot (h.q i) (corrected i))
def u : Configuration 11 := fun i => direction (h.q i) (corrected i) r (h.β i)

theorem q_unit : OnUnitSphere h.q :=
  onUnitSphere_rotate h.B h.orth _ (fun i => h.sphere (h.σ i))

theorem energy_eq : energy h.q = energy p := by
  rw [q, energy_rotate _ h.orth, energy_reindex]

theorem angle_sum : ∑ i, h.β i ^ 2 = r ^ 2 := h.attained

theorem angle_bounds (i : Fin 11) : 0 ≤ h.β i ∧ h.β i ≤ r :=
  ⟨Real.arccos_nonneg _, le_of_sq_le_sq
    ((Finset.single_le_sum (fun j _ => sq_nonneg (h.β j)) (Finset.mem_univ i)).trans_eq h.angle_sum)
    h.pos.le⟩

theorem angle_dot (i : Fin 11) : dot (h.q i) (corrected i) = Real.cos (h.β i) :=
  let hb := dot_bounds (h.q_unit i) (corrected_unit i)
  (Real.cos_arccos hb.1 hb.2).symm

theorem sinc (i : Fin 11) : 0 < Real.sinc (h.β i) :=
  sinc_pos (h.angle_bounds i).1 ((h.angle_bounds i).2.trans h.upper)

theorem tangent (i : Fin 11) : dot (h.u i) (corrected i) = 0 :=
  direction_tangent (corrected_unit i) (h.angle_dot i)

theorem reconstruct (i : Fin 11) (k : Fin 3) :
    h.q i k = Real.cos (h.β i) * corrected i k + (r * Real.sinc (h.β i)) * h.u i k :=
  direction_reconstruct h.pos (h.sinc i) k

theorem row_sq (i : Fin 11) : (∑ k, h.u i k ^ 2) = h.β i ^ 2 / r ^ 2 :=
  direction_norm (corrected_unit i) (h.q_unit i) (h.angle_dot i) h.pos (h.sinc i)

theorem unit : ∑ i, ∑ k, h.u i k ^ 2 = 1 := by
  simp_rw [h.row_sq]
  rw [← Finset.sum_div, h.angle_sum, div_self (pow_ne_zero 2 h.pos.ne')]

end Registered
end
end Thomson.DelaunayHandoff.ShellPhysical

open Thomson.DelaunayHandoff.ShellPhysical
#print axioms registration_interval
#print axioms Registered.tangent
#print axioms Registered.reconstruct
#print axioms Registered.unit
#print axioms Registered.energy_eq


/-!
# Rotational gauge of an attained product-angle minimizer

Use three coordinate-plane variations of the common frame. At a coincident
row `arccos` alone does not have a finite derivative. Use an upper contact
function π²/2·(1−dot) there, whose composition also has derivative zero.
-/

namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section

/-- At a coincident point use a smooth upper contact function. -/
def contact (a x : ℝ) : ℝ :=
  if a = 1 then (Real.pi ^ 2 / 2) * (1 - x) else Real.arccos x ^ 2

theorem contact_diag (x : ℝ) : contact x x = Real.arccos x ^ 2 := by
  by_cases h : x = 1 <;> simp [contact, h]

theorem contact_upper {x : ℝ} (a : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    Real.arccos x ^ 2 ≤ contact a x := by
  by_cases h : a = 1
  · simp only [contact, if_pos h]
    have hb := Real.cos_le_one_sub_mul_cos_sq (x := Real.arccos x)
      (by rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi x)
    rw [Real.cos_arccos hl hu] at hb
    have hp := sq_pos_of_pos Real.pi_pos
    field_simp at hb
    linarith only [hb]
  · simp [contact, h]

theorem contact_deriv {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hup : ∀ t, f t ≤ 1) (hs : Real.arccos (f 0) ≤ 37 / 50) :
    HasDerivAt (fun t => contact (f 0) (f t))
      (-2 * (d / Real.sinc (Real.arccos (f 0)))) 0 := by
  by_cases h : f 0 = 1
  · have hm : IsLocalMax f 0 := Filter.Eventually.of_forall fun t => (hup t).trans_eq h.symm
    have hd := hm.hasDerivAt_eq_zero hf
    simp only [contact, if_pos h]
    convert (hf.const_sub 1).const_mul (Real.pi ^ 2 / 2) using 1
    simp [hd]
  · have hne : f 0 ≠ -1 := by
      intro he
      rw [he, Real.arccos_neg_one] at hs
      linarith [Real.pi_gt_three]
    have hn : 0 < Real.arccos (f 0) := Real.arccos_pos.mpr (lt_of_le_of_ne (hup 0) h)
    have hp := Real.sin_pos_of_pos_of_lt_pi hn (by linarith [Real.pi_gt_three])
    simp only [contact, if_neg h]
    convert ((Real.hasDerivAt_arccos hne h).comp 0 hf).fun_pow 2 using 1
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [Real.sinc_of_ne_zero hn.ne', ← Real.sin_arccos]
    field_simp
    <;> ring

/-- Simultaneous rotation of the rows of B in the (s 0,s 1) plane. -/
def turn (B : Fin 3 → Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  ![Real.cos t * B (s 0) j - Real.sin t * B (s 1) j,
    Real.sin t * B (s 0) j + Real.cos t * B (s 1) j, B (s 2) j] (s.symm i)

theorem turn_orth {B : Fin 3 → Fin 3 → ℝ} (hB : ColumnsOrthonormal B)
    (s : Equiv.Perm (Fin 3)) (t : ℝ) : ColumnsOrthonormal (turn B s t) := by
  intro i j
  rw [← hB i j, ← Equiv.sum_comp s (fun k => turn B s t k i * turn B s t k j),
    ← Equiv.sum_comp s (fun k => B k i * B k j)]
  simp [Fin.sum_univ_three,turn]
  linear_combination (B (s 0) i * B (s 0) j + B (s 1) i * B (s 1) j) *
    Real.sin_sq_add_cos_sq t

/-- Coordinate of y ∧ c in the selected plane. -/
def area (s : Equiv.Perm (Fin 3)) (y c : Fin 3 → ℝ) : ℝ :=
  y (s 0) * c (s 1) - y (s 1) * c (s 0)

theorem turn_dot (B : Fin 3 → Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) (t : ℝ)
    (x c : Fin 3 → ℝ) :
    dot (lin (turn B s t) x) c =
      dot (lin B x) c +
      (Real.cos t - 1) * (lin B x (s 0) * c (s 0) + lin B x (s 1) * c (s 1)) +
      Real.sin t * area s (lin B x) c := by
  unfold dot area
  rw [← Equiv.sum_comp s (fun k => lin (turn B s t) x k * c k),
    ← Equiv.sum_comp s (fun k => lin B x k * c k)]
  simp [Fin.sum_univ_three,lin,turn]
  ring

theorem turn_deriv (B : Fin 3 → Fin 3 → ℝ) (s : Equiv.Perm (Fin 3))
    (x c : Fin 3 → ℝ) :
    HasDerivAt (fun t => dot (lin (turn B s t) x) c) (area s (lin B x) c) 0 := by
  simp_rw [turn_dot]
  convert (((Real.hasDerivAt_cos 0).sub_const 1).mul_const
    (lin B x (s 0) * c (s 0) + lin B x (s 1) * c (s 1)) |>.const_add
      (dot (lin B x) c)).add ((Real.hasDerivAt_sin 0).mul_const (area s (lin B x) c)) using 1
  simp

namespace Registered
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

/-- In normalized physical coordinates the antisymmetric part of the
correlation between the archived center and the displacement vanishes. -/
theorem gauge (s : Equiv.Perm (Fin 3)) : ∑ i, area s (h.u i) (corrected i) = 0 := by
  let f (i : Fin 11) (t : ℝ) := dot (lin (turn h.B s t) (p (h.σ i))) (corrected i)
  have f0 (i : Fin 11) : f i 0 = dot (h.q i) (corrected i) := by
    simp [f,turn_dot,q,rotate]
  have fb (i : Fin 11) (t : ℝ) : -1 ≤ f i t ∧ f i t ≤ 1 :=
    dot_bounds ((sqNorm_lin _ (turn_orth h.orth s t) (p (h.σ i))).trans (h.sphere _))
      (corrected_unit i)
  let F (t : ℝ) := ∑ i, contact (f i 0) (f i t)
  have F0 : F 0 = r ^ 2 := by
    simp only [F, contact_diag, f0]
    exact h.angle_sum
  have Fmin : IsLocalMin F 0 := by
    apply Filter.Eventually.of_forall
    intro t
    calc
      F 0 = r ^ 2 := F0
      _ = sInf (orbitAngleSquares p) := h.radius.symm
      _ ≤ angleSqAtPose p h.σ (turn h.B s t) := inf_le_pose _ _ _ (turn_orth h.orth s t)
      _ ≤ F t := Finset.sum_le_sum fun i _ =>
        contact_upper _ (fb i t).1 (fb i t).2
  have deriv (i : Fin 11) :
      HasDerivAt (fun t => contact (f i 0) (f i t))
        (-2 * r * area s (h.u i) (corrected i)) 0 := by
    have hs : Real.arccos (f i 0) ≤ 37 / 50 := by
      rw [f0]
      exact (h.angle_bounds i).2.trans h.upper
    have hd : HasDerivAt (f i) (area s (h.q i) (corrected i)) 0 :=
      turn_deriv h.B s (p (h.σ i)) (corrected i)
    refine (contact_deriv hd (fun t => (fb i t).2) hs).congr_deriv ?_
    rw [f0]
    change -2 * (area s (h.q i) (corrected i) / Real.sinc (h.β i)) = _
    have hp := h.sinc i
    unfold area
    rw [h.reconstruct i (s 0), h.reconstruct i (s 1)]
    field_simp
    <;> ring
  have dF : HasDerivAt F (∑ i, -2 * r * area s (h.u i) (corrected i)) 0 :=
    HasDerivAt.fun_sum (fun i _ => deriv i)
  have H := Fmin.hasDerivAt_eq_zero dF
  rw [← Finset.mul_sum] at H
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by norm_num) h.pos.ne')

end Registered
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.gauge


/-! Reconstruction from any fixed 33 × 19 frame.  The input is a unit
ambient tangent vector and its 14 exact normal equations.  It suffices to
price the entries of I − TTᵀ modulo those equations once, independent of
the points in a shell. No interval search for a second pose is needed.
-/

namespace Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
namespace Frame
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def push (T : I → J → ℝ) (z : J → ℝ) (i : I) : ℝ :=
  ∑ j, T i j * z j

def pull (T : I → J → ℝ) (v : I → ℝ) (j : J) : ℝ :=
  ∑ i, T i j * v i

def defect (T : I → J → ℝ) (K : I → I → ℝ) (i k : I) : ℝ :=
  (if i = k then 1 else 0) - (∑ j, T i j * T k j) - K i k

theorem apply_defect (T : I → J → ℝ) (K : I → I → ℝ) {v : I → ℝ}
    (hK : ∀ i, ∑ k, K i k * v k = 0) (i : I) :
    ∑ k, defect T K i k * v k = v i - push T (pull T v) i := by
  unfold defect
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hK, sub_zero]
  congr 1
  · simp
  · simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [push, pull, Finset.mul_sum]

theorem recover (T : I → J → ℝ) (K : I → I → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (hdef : ∀ i k, |defect T K i k| ≤ ε) {v : I → ℝ}
    (hK : ∀ i, ∑ k, K i k * v k = 0) (hv : ∑ i, v i ^ 2 = 1)
    {L : ℝ} (hL : 0 ≤ L) (hcard : (Fintype.card I : ℝ) ≤ L ^ 2) :
    (∀ i, |v i - push T (pull T v) i| ≤ ε * L) ∧
      |1 - ∑ j, pull T v j ^ 2| ≤ ε * L ^ 2 := by
  have hnorm : ∑ i, |v i| ≤ L := by
    have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
    simp only [sq_abs, Finset.card_univ, hv, mul_one] at hs
    exact le_of_sq_le_sq (hs.trans hcard) hL
  have herr (i : I) : |v i - push T (pull T v) i| ≤ ε * L := by
    rw [← apply_defect T K hK i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k, ε * |v k| := Finset.sum_le_sum (fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hdef i k) (abs_nonneg _))
      _ ≤ ε * L := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hnorm he
  refine ⟨herr, ?_⟩
  have hpush : (∑ i, push T (pull T v) i * v i) = ∑ j, pull T v j ^ 2 := by
    unfold push
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    calc
      _ = ∑ i, pull T v j * (T i j * v i) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← Finset.mul_sum, sq]; rfl
  have heq : (∑ i, (v i - push T (pull T v) i) * v i) = 1 - ∑ j, pull T v j ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← pow_two, hv, hpush]
  rw [← heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ε * L * |v i| := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (herr i) (abs_nonneg _))
    _ ≤ ε * L ^ 2 := by
      rw [← Finset.mul_sum, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (mul_nonneg he hL)

end Frame

open N11ArchiveKernel
abbrev Site := Fin 11 × Fin 3
/-- Arbitrary row combinations of the 11 radial and three rotational
annihilators. The coefficients may be approximate inverse-inertia rows. -/
def nullRow (b : Fin 11 → ℝ) (w : Fin 3 → ℝ) (t : Site) : ℝ :=
  b t.1 * corrected t.1 t.2 + rotationField w corrected t.1 t.2

namespace Registered
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def flat (t : Site) : ℝ := h.u t.1 t.2

theorem flat_unit : ∑ t, h.flat t ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  exact h.unit

theorem rotations (w : Fin 3 → ℝ) :
    ∑ i, dot (rotationField w corrected i) (h.u i) = 0 := by
  let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s₂ : Equiv.Perm (Fin 3) := Equiv.refl _
  have heq (i : Fin 11) :
      dot (rotationField w corrected i) (h.u i) =
        w 0 * area s₀ (h.u i) (corrected i) +
        w 1 * area s₁ (h.u i) (corrected i) -
        w 2 * area s₂ (h.u i) (corrected i) := by
    simp [rotationField, dot, Fin.sum_univ_three, area, s₀, s₁, s₂,
      Equiv.swap_apply_def, cross_apply, Matrix.cons_val_two]
    <;> ring
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.gauge]
  ring

theorem annihilated (b : Fin 11 → ℝ) (w : Fin 3 → ℝ) :
    ∑ t, nullRow b w t * h.flat t = 0 := by
  rw [Fintype.sum_prod_type]
  have heq (i : Fin 11) :
      (∑ k, nullRow b w (i,k) * h.flat (i,k)) =
        b i * dot (h.u i) (corrected i) + dot (rotationField w corrected i) (h.u i) := by
    simp only [nullRow, flat, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [heq, h.tangent, mul_zero, zero_add]
  exact h.rotations w

theorem recover (T : Site → Fin 19 → ℝ) (b : Site → Fin 11 → ℝ) (w : Site → Fin 3 → ℝ)
    {ε : ℝ} (he : 0 ≤ ε)
    (hdef : ∀ i k, |Frame.defect T (fun i => nullRow (b i) (w i)) i k| ≤ ε) :
    (∀ i, |h.flat i - Frame.push T (Frame.pull T h.flat) i| ≤ ε * 6) ∧
      |1 - ∑ j, Frame.pull T h.flat j ^ 2| ≤ ε * 6 ^ 2 := by
  apply Frame.recover T _ he hdef (fun i => h.annihilated (b i) (w i)) h.flat_unit
  · norm_num
  · norm_num [Site]

end Registered
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.recover
