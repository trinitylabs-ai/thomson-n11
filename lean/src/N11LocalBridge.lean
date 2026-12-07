import Mathlib
import N11GaugeCompleteness

/-!
# N=11 local bridge: what the exact root and broad certificates must deliver

`LocalCertificate` lists, for the actual chart energy
`z ↦ Thomson.energy (configuration z)`, the two facts that the external exact
certificates (root 327 and broad 332) assert:

* `critical`: a critical point `zstar` of the chart energy in the chart cube;
* `growth`: quadratic growth of the energy around `zstar` on the cube of
  radius `R` around the chart centre.

Neither fact is established in Lean here; both are fields of the structure.
From them this file derives, with the gauge-completeness theorem, that the
root configuration is admissible, stationary for all tangent velocities, and
the unique minimiser on the cube.

Written by Claude (advisory).  No `sorry` or new `axiom` occurs in this file.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart
open ThomsonStationarity
noncomputable section

/-- The facts to be supplied by the exact local certificates. -/
structure LocalCertificate where
  /-- The root in chart parameters. -/
  zstar : Parameters
  mem : InCube zstar
  /-- OBLIGATION (root 327): `zstar` is a critical point of the chart energy. -/
  critical : ChartCritical zstar
  /-- Radius of the cube, around the chart centre, on which growth is certified. -/
  R : ℝ
  R_le : R ≤ radius
  /-- Quadratic growth coefficient. -/
  k : ℝ
  k_pos : 0 < k
  /-- OBLIGATION (broad 332): quadratic growth on the cube of radius `R`. -/
  growth : ∀ z : Parameters, (∀ j, |z j - center j| ≤ R) →
    Thomson.energy (configuration zstar) + k * ∑ j : Fin 19, (z j - zstar j) ^ 2
      ≤ Thomson.energy (configuration z)

theorem LocalCertificate.root_admissible (C : LocalCertificate) :
    Thomson.OnUnitSphere (configuration C.zstar)
      ∧ Thomson.NoCollisions (configuration C.zstar) :=
  full_cube_admissible C.zstar C.mem

/-- The root is stationary on the product of spheres, for all tangent velocities. -/
theorem LocalCertificate.root_stationary (C : LocalCertificate) :
    Thomson.Stationary (configuration C.zstar) :=
  stationary_of_chartCritical C.zstar C.mem C.critical

/-- On the certified cube the root energy is a lower bound. -/
theorem LocalCertificate.local_lower (C : LocalCertificate) (z : Parameters)
    (hz : ∀ j, |z j - center j| ≤ C.R) :
    Thomson.energy (configuration C.zstar) ≤ Thomson.energy (configuration z) := by
  have h := C.growth z hz
  have hs : 0 ≤ ∑ j : Fin 19, (z j - C.zstar j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hks := mul_nonneg C.k_pos.le hs
  linarith

/-- On the certified cube the root is the only configuration with the root energy. -/
theorem LocalCertificate.eq_root (C : LocalCertificate) (z : Parameters)
    (hz : ∀ j, |z j - center j| ≤ C.R)
    (hE : Thomson.energy (configuration z) = Thomson.energy (configuration C.zstar)) :
    z = C.zstar := by
  have h := C.growth z hz
  have hs : 0 ≤ ∑ j : Fin 19, (z j - C.zstar j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hle : ∑ j : Fin 19, (z j - C.zstar j) ^ 2 ≤ 0 := by
    by_contra hc
    have hpos := not_le.mp hc
    have hkpos := mul_pos C.k_pos hpos
    linarith
  have hzero : ∑ j : Fin 19, (z j - C.zstar j) ^ 2 = 0 := le_antisymm hle hs
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j - C.zstar j))).mp hzero j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

end
end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.LocalCertificate.root_stationary
#print axioms ThomsonN11Stationarity.LocalCertificate.eq_root
