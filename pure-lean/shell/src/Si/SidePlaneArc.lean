import SidePlaneLoss
import ShellPhysicalKLSeal
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Finset Frame33 Frame33.KL Transfer BridgeMove N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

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


theorem triangle3 {x y z : Fin 3 → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (hy : ∑ k, y k ^ 2 = 1) (hz : ∑ k, z k ^ 2 = 1) :
    angle x z ≤ angle x y + angle y z := by
  unfold angle
  rw [← angle_lift hx hz, ← angle_lift hx hy, ← angle_lift hy hz]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

theorem missing_arc {p : Entry} {c : Fin 4 → ℝ} {x : Fin 19 → ℝ}
    {z : ℝ} (hCap : Cap (Archive.chart 1 x) z) {a b : Fin 11} (hab : a ≠ b)
    {s : ℝ} (hs : s + angle (completed p c a) (completed p c b) ≤ Real.arccos z) :
    s ≤ displacement p c x a + displacement p c x b := by
  have ha := Archive.chart_unit 1 x
  have hb : OnUnitSphere (completed p c) := Archive.chart_unit 1 _
  have hu : Real.arccos z ≤ angle (Archive.chart 1 x a) (Archive.chart 1 x b) :=
    Real.antitone_arccos (hCap _ _ hab)
  have h1 := triangle3 (ha a) (hb a) (ha b)
  have h2 := triangle3 (hb a) (hb b) (ha b)
  have h3 : angle (completed p c b) (Archive.chart 1 x b) =
      angle (Archive.chart 1 x b) (completed p c b) := by
    unfold angle
    rw [dot_comm]
  unfold displacement
  linarith only [hs,hu,h1,h2,h3]

theorem cut_four {p : Entry} (hp : KL.valid p) {c : Fin 4 → ℝ} {x : Fin 19 → ℝ}
    (hx : lengthSq x ≤ 1) (hc : ∀ i, speed (Archive.tangent (complete p c) i) ≤ 2)
    {z : ℝ} (hCap : Cap (Archive.chart 1 x) z) {a b d e : Fin 11}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s + angle (completed p c a) (completed p c b) ≤ Real.arccos z)
    (hv : t + angle (completed p c d) (completed p c e) ≤ Real.arccos z) :
    costPlane p c (project p x) + lambda * ((s^2+t^2)/2) ≤ lengthSq x := by
  have h := four_lost hab had hae hbd hbe hde (m:=displacement p c x)
    hs ht (missing_arc hCap hab hu) (missing_arc hCap hde hv)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h lambda_pos.le) _).trans
    (angled_plane hp c x hx hc)
end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.cut_four
