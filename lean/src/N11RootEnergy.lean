import Mathlib
import N11RootTheorem

/-!
# N=11 root: the certificate together with an enclosure of the root energy

The root lies in the tiny cube, so its energy lies in the kernel-checked value
enclosure of the chart energy over that cube.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData ThomsonN11Stationarity

noncomputable section

/-- Literal bounds (times `2^96`) for the chart energy on the tiny cube. -/
def energyLo : Int := 3216382178365214334018818794203
def energyHi : Int := 3216382178365214345369510938663

/-- The summed value enclosure over the tiny cube lies in the literal interval. -/
theorem energy_lit_ok : (sumV jetsTinyLit).within ⟨energyLo, energyHi⟩ = true := by
  decide +kernel

theorem energy_tiny {zs : Parameters} (hzs : zs ∈ cube rT) :
    (energyLo : ℝ) / (S : ℝ) ≤ Thomson.energy (configuration zs)
      ∧ Thomson.energy (configuration zs) ≤ (energyHi : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have h := mem_within (total_v (tinyOK hzs)) energy_lit_ok
  rw [energy_eq]
  obtain ⟨h1, h2⟩ := h
  exact ⟨(div_le_iff₀ hS).mpr h1, (le_div_iff₀ hS).mpr h2⟩

/-- The certificate attached to a critical point in the tiny cube. -/
def certOf (zs : Parameters) (hzs : zs ∈ cube rT) (hg : ∀ i : Fin 19, E.g (ext zs) i = 0) :
    LocalCertificate where
  zstar := zs
  mem := fun j => le_trans (hzs j) (by norm_num [rT, radius])
  critical := critical_of_grad hzs hg
  R := 19 / 20000
  R_le := by norm_num [radius]
  k := (kFix : ℝ) / (S : ℝ)
  k_pos := k_facts.2
  growth := fun z hz => by
    rw [energy_eq, energy_eq]
    exact growth_of_hessian_lower E ThomsonN11ChartData.center rB kR
      (fun z hz => E_exact_broad hz) (fun z hz u => hess_pos hz u) zs z
      (fun j => le_trans (hzs j) (by norm_num [rT, rB])) hz hg

/-- The local certificate of the N=11 root with a two-sided bound for the
root energy. -/
theorem local_certificate_with_energy :
    ∃ C : LocalCertificate, C.R = 19 / 20000 ∧ C.k = (kFix : ℝ) / (S : ℝ)
      ∧ (∀ j, |C.zstar j - ThomsonN11ChartData.center j| ≤ 1 / 10 ^ 18)
      ∧ (40596450508190605 : ℝ) / 10 ^ 15 ≤ Thomson.energy (configuration C.zstar)
      ∧ Thomson.energy (configuration C.zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15 := by
  obtain ⟨zs, hzs, hg⟩ := root_exists
  obtain ⟨h1, h2⟩ := energy_tiny hzs
  refine ⟨certOf zs hzs hg, rfl, rfl, fun j => hzs j, ?_, ?_⟩
  · refine le_trans ?_ h1
    norm_num [energyLo, S]
  · refine le_trans h2 ?_
    norm_num [energyHi, S]

end

end N11Root

#print axioms N11Root.energy_lit_ok
#print axioms N11Root.local_certificate_with_energy
