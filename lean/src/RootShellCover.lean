import PhysicalRootHandoff
import Mathlib.Tactic

/-!
# Root shell cover from the Lean core radius to 37/50, as one premise

Draft by Claude, 2026-12-04.  NOT COMPILED BY ITS AUTHOR (no Lean in the author's sandbox).
No `sorry`, no `axiom`, no `native_decide`.

Every externally certified radial band is a hypothesis (`ExternalBands`).  Nothing about any
certificate is asserted here.  The file proves only that the listed bands leave no gap between
the Lean core radius and 37/50, and hands the result to
`Thomson.DelaunayHandoff.global_of_outside_and_inner_annulus`.

Distance: `sInf (orbitAngleSquares p)`, the squared nearest-root product-angle distance over one
orthogonal frame and all relabelings, the same quantity as in `PhysicalCore` and `WithinRadius`.
-/
namespace Thomson.DelaunayHandoff.RootCover
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel
noncomputable section

/-- Every competitive configuration (unit sphere, collision free, stationary, energy at most U)
whose nearest-root distance lies in the closed range from `lo` to `hi` has energy at least U. -/
def Band (lo hi : ℝ) : Prop :=
  ∀ p : Configuration 11, Competitive p →
    lo ^ 2 ≤ sInf (orbitAngleSquares p) → sInf (orbitAngleSquares p) ≤ hi ^ 2 →
    comparisonU ≤ energy p

theorem sqMono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have k : 0 ≤ (y - x) * (y + x) :=
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hx.trans h) hx)
  nlinarith [k]

/-- A band is inherited by any closed sub-range (for receipts that overlap their neighbours). -/
theorem band_mono {a a' b b' : ℝ} (h : Band a' b') (ha0 : 0 ≤ a') (ha : a' ≤ a)
    (hb0 : 0 ≤ b) (hb : b ≤ b') : Band a b := by
  intro p hp lo hi
  exact h p hp ((sqMono ha0 ha).trans lo) (hi.trans (sqMono hb0 hb))

theorem band_congr {a a' b b' : ℝ} (h : Band a b) (ha : a = a') (hb : b = b') : Band a' b' := by
  subst ha
  subst hb
  exact h

/-- Two bands sharing an endpoint.  The shared endpoint is covered by both. -/
theorem band_join {a b c : ℝ} (h₁ : Band a b) (h₂ : Band b c) : Band a c := by
  intro p hp lo hi
  rcases le_total (sInf (orbitAngleSquares p)) (b ^ 2) with h | h
  · exact h₁ p hp lo h
  · exact h₂ p hp h hi

/-- Consecutive bands along a sequence of breakpoints merge into one. -/
theorem band_chain (r : ℕ → ℝ) (n : ℕ) (h : ∀ k : ℕ, k ≤ n → Band (r k) (r (k + 1))) :
    Band (r 0) (r (n + 1)) := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact band_join (ih (fun k hk => h k (Nat.le_succ_of_le hk))) (h (n + 1) le_rfl)

/-- Equally spaced breakpoints `(base + k) / den`. -/
def grid (den base : ℝ) (k : ℕ) : ℝ := (base + (k : ℝ)) / den

/-- The external root receipts as of 2026-12-04, one field per source.  Radii are exact rationals.
Paths are relative to `side_experiments/`. -/
structure ExternalBands : Prop where
  /-- `n11_main_root074_ancestors_exact_20261203/early_root/EARLY_ROOT.json`:
  E ≥ U + 1e-11 on the whole range 1/10000 … 11/50. -/
  early : Band (1 / 10 ^ 4) (11 / 50)
  /-- `n11_claude_shell_exact_20261122/root_low_20261204/work/pure_*/EXACT_96.json`:
  five shells of width 1/50 from 11/50 to 16/50, no localizer. -/
  noLocalizer : ∀ k : ℕ, k ≤ 4 → Band (grid 50 11 k) (grid 50 11 (k + 1))
  /-- `n11_main_gemini_exact_handoff_20261203/root_late/work/tight_*/EXACT_*.json`:
  five shells of width 1/50 from 16/50 to 21/50, nearest-copy halfspaces and the pair cap. -/
  nearestCopy : ∀ k : ℕ, k ≤ 4 → Band (grid 50 16 k) (grid 50 16 (k + 1))
  /-- `…handoff…/root_late/VERIFIED_ANNULI.json`: 21/50 to 9/20. -/
  annuli : Band (21 / 50) (9 / 20)
  /-- `…handoff…/root_late/REGISTERED_46_69.json`: 24 shells of width 1/100 from 45/100 to 69/100. -/
  registered : ∀ k : ℕ, k ≤ 23 → Band (grid 100 45 k) (grid 100 45 (k + 1))
  /-- `n11_main_exact_shell072_20261125` and `n11_side_whole_shell_073153635_exact_20261125`. -/
  november : Band (69 / 100) (14630727 / 20000000)
  /-- `…root074…/narrow_before/STATIONARY.json` with `lean/StationaryBridge.lean`.
  This band uses stationarity; `Band` supplies it through `Competitive`. -/
  bridge : Band (14630727 / 20000000) (1170599 / 1600000)
  /-- `…root074…/sector_inside/COMPLETE.json` and `residual_grid/replay_original_drs`
  (the outer grid was still running when this file was written). -/
  last : Band (1170599 / 1600000) (37 / 50)

/-- The listed bands leave no gap from 1/10000 to 37/50. -/
theorem cover (h : ExternalBands) : Band (1 / 10 ^ 4) (37 / 50) := by
  have a0 : grid 50 11 0 = 11 / 50 := by unfold grid; norm_num
  have a1 : grid 50 11 (4 + 1) = 8 / 25 := by unfold grid; norm_num
  have b0 : grid 50 16 0 = 8 / 25 := by unfold grid; norm_num
  have b1 : grid 50 16 (4 + 1) = 21 / 50 := by unfold grid; norm_num
  have c0 : grid 100 45 0 = 9 / 20 := by unfold grid; norm_num
  have c1 : grid 100 45 (23 + 1) = 69 / 100 := by unfold grid; norm_num
  have hA : Band (11 / 50) (8 / 25) :=
    band_congr (band_chain (grid 50 11) 4 h.noLocalizer) a0 a1
  have hB : Band (8 / 25) (21 / 50) :=
    band_congr (band_chain (grid 50 16) 4 h.nearestCopy) b0 b1
  have hC : Band (9 / 20) (69 / 100) :=
    band_congr (band_chain (grid 100 45) 23 h.registered) c0 c1
  have h1 : Band (1 / 10 ^ 4) (8 / 25) := band_join h.early hA
  have h2 : Band (1 / 10 ^ 4) (21 / 50) := band_join h1 hB
  have h3 : Band (1 / 10 ^ 4) (9 / 20) := band_join h2 h.annuli
  have h4 : Band (1 / 10 ^ 4) (69 / 100) := band_join h3 hC
  have h5 : Band (1 / 10 ^ 4) (14630727 / 20000000) := band_join h4 h.november
  have h6 : Band (1 / 10 ^ 4) (1170599 / 1600000) := band_join h5 h.bridge
  exact band_join h6 h.last

/-- The annulus premise of `global_of_outside_and_inner_annulus` at radius 37/50.
The Lean core radius 498999999999/10^15 lies above 1/10000, so the core and `early` overlap. -/
theorem annulus (h : ExternalBands) :
    ∀ p, Competitive p → InnerAnnulus (WithinRadius (37 / 50)) p → comparisonU ≤ energy p := by
  intro p hp hin
  obtain ⟨lo, hi⟩ := (inner_annulus_at_radius (37 / 50) p).mp hin
  have core : (1 / 10 ^ 4 : ℝ) ^ 2 ≤ physicalCoreRadius ^ 2 := by
    norm_num [physicalCoreRadius]
  exact cover h p hp (core.trans lo.le) hi

/-- With the root bands supplied, only the exterior (distance above 37/50) is left. -/
theorem global_of_bands_and_outside (h : ExternalBands)
    (outside : OutsideExcluded (WithinRadius (37 / 50))) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_of_outside_and_inner_annulus (WithinRadius (37 / 50)) outside (annulus h)

end
end Thomson.DelaunayHandoff.RootCover

#print axioms Thomson.DelaunayHandoff.RootCover.cover
#print axioms Thomson.DelaunayHandoff.RootCover.annulus
#print axioms Thomson.DelaunayHandoff.RootCover.global_of_bands_and_outside
