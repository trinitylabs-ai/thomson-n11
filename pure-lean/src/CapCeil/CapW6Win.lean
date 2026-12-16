import CapCeil.CapW6Main

/-! # Covering radius row w6 (`[53°, 213/4°]`, margin `1131/400000`) -/

namespace Thomson.CapW6
open Thomson.Cap3

theorem w6_row (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (h1 : (53 : ℝ) ≤ r) (h2 : r ≤ (213 / 4 : ℝ)) :
    (1131 / 400000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have h := row_of_main3 p r hs hr hM (53 : ℚ) (213 / 4 : ℚ) (149581 / 250000 : ℚ) (3009077 / 5000000 : ℚ)
    (1623971120337 / 40000000000 : ℚ) (1131 / 400000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact cos5325_ge) (by push_cast; exact cos5300_le) (by norm_num)
    (fun c s lam hy hb ho hsB hs1 hs2 hout hbb hbo hoo hlam0 hlam1 hcomb => by
      have m := mainW c s lam hy hb ho hsB hs1 hs2 hout
        (fun a a' hne => by push_cast; exact hbb a a' hne)
        (fun a m => by push_cast; exact hbo a m)
        (fun m m' hne => by push_cast; exact hoo m m' hne)
        hlam0 hlam1 hcomb
      push_cast; exact m)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h; exact h

end Thomson.CapW6
