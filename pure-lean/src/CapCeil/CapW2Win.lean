import CapCeil.CapW2Main

/-! # Covering radius row w2 (`[52°, 209/4°]`, margin `1155453/500000000`) -/

namespace Thomson.CapW2
open Thomson.Cap3

theorem w2_row (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (hst : Thomson.Stationary p)
    (h1 : (52 : ℝ) ≤ r) (h2 : r ≤ (209 / 4 : ℝ)) :
    (1155453 / 500000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have h := row_of_main3_stat p r hs hr hM (52 : ℚ) (209 / 4 : ℚ) (6122167 / 10000000 : ℚ) (3078309 / 5000000 : ℚ)
    (811975228303 / 20000000000 : ℚ) (1155453 / 500000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact cos5225_ge) (by push_cast; exact cos5200_le) (by norm_num)
    (fun c s lam hst_c hy hb ho hsB hs1 hs2 hout hbb hbo hoo hlam0 hlam1 hcomb => by
      have m := mainW c s lam hst_c hy hb ho hsB hs1 hs2 hout
        (fun a a' hne => by push_cast; exact hbb a a' hne)
        (fun a m => by push_cast; exact hbo a m)
        (fun m m' hne => by push_cast; exact hoo m m' hne)
        hlam0 hlam1 hcomb
      push_cast; exact m)
    hst (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h; exact h

end Thomson.CapW2
