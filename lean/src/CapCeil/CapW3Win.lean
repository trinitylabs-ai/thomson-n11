import CapCeil.CapW3Main

/-! # Covering radius row w3 (`[209/4°, 105/2°]`, margin `962861/1000000000`) -/

namespace Thomson.CapW3
open Thomson.Cap3

theorem w3_row (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (h1 : (209 / 4 : ℝ) ≤ r) (h2 : r ≤ (105 / 2 : ℝ)) :
    (962861 / 1000000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have h := row_of_main3 p r hs hr hM (209 / 4 : ℚ) (105 / 2 : ℚ) (6087607 / 10000000 : ℚ) (6122177 / 10000000 : ℚ)
    (40597413370091 / 1000000000000 : ℚ) (962861 / 1000000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact cos5250_ge) (by push_cast; exact cos5225_le) (by norm_num)
    (fun c s lam hy hb ho hsB hs1 hs2 hout hbb hbo hoo hlam0 hlam1 hcomb => by
      have m := mainW c s lam hy hb ho hsB hs1 hs2 hout
        (fun a a' hne => by push_cast; exact hbb a a' hne)
        (fun a m => by push_cast; exact hbo a m)
        (fun m m' hne => by push_cast; exact hoo m m' hne)
        hlam0 hlam1 hcomb
      push_cast; exact m)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h; exact h

end Thomson.CapW3
