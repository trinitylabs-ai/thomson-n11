import CapCeil.CapW7Main

/-! # Covering radius row w7 (`[213/4°, 55°]`, margin `4245861/1000000000`) -/

namespace Thomson.CapW7
open Thomson.Cap3

private theorem tb53_w7 : Thomson.AngleCert.tb 53 =
    ⟨⟨11101518102704652061, 11101533273605974545⟩, ⟨14732216306392877116, 14732229859696611293⟩⟩ := rfl

private theorem tb55_w7 : Thomson.AngleCert.tb 55 =
    ⟨⟨10580608841131338429, 10580622906299675946⟩, ⟨15110680151191879625, 15110692588528357128⟩⟩ := rfl

theorem cos5500_ge : (5735759 / 10000000 : ℝ) ≤ Real.cos ((55 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 55 0 1 55 (5735759 / 10000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb55_w7]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5325_le : Real.cos ((213 / 4 : ℝ) * Real.pi / 180) ≤ (23933 / 40000 : ℝ) := by
  simpa using cos_hi_sound 53 1 4 (213 / 4) (23933 / 40000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb53_w7]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem w7_row (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (h1 : (213 / 4 : ℝ) ≤ r) (h2 : r ≤ (55 : ℝ)) :
    (1362696 / 1000000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have h := row_of_main3 p r hs hr hM (213 / 4 : ℚ) (55 : ℚ) (5735759 / 10000000 : ℚ) (23933 / 40000 : ℚ)
    (2537543523133 / 62500000000 : ℚ) (4245861 / 1000000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact cos5500_ge) (by push_cast; exact cos5325_le) (by norm_num)
    (fun c s lam hy hb ho hsB hs1 hs2 hout hbb hbo hoo hlam0 hlam1 hcomb => by
      have m := mainW c s lam hy hb ho hsB hs1 hs2 hout
        (fun a a' hne => by push_cast; exact hbb a a' hne)
        (fun a m => by push_cast; exact hbo a m)
        (fun m m' hne => by push_cast; exact hoo m m' hne)
        hlam0 hlam1 hcomb
      push_cast; exact m)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h
  linarith [show (1362696 / 1000000000 : ℝ) ≤ (4245861 / 1000000000 : ℝ) by norm_num]

end Thomson.CapW7
