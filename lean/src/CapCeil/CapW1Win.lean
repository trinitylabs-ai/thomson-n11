import CapCeil.CapW1Main

/-! # Covering radius row w1 (`[207/4°, 52°]`, margin `758349/1000000000`) -/

namespace Thomson.CapW1
open Thomson.Cap3

theorem w1_row (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p) (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (hst : Thomson.Stationary p)
    (h1 : (207 / 4 : ℝ) ≤ r) (h2 : r ≤ (52 : ℝ)) :
    (758349 / 1000000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have h := row_of_main3_stat p r hs hr hM (207 / 4 : ℚ) (52 : ℚ) (6156609 / 10000000 : ℚ) (1238189 / 2000000 : ℚ)
    (20298604428689 / 500000000000 : ℚ) (758349 / 1000000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact cos5200_ge) (by push_cast; exact cos5175_le) (by norm_num)
    (fun c s lam hst_c hy hb ho hsB hs1 hs2 hout hbb hbo hoo hlam0 hlam1 hcomb => by
      have m := mainW c s lam hst_c hy hb ho hsB hs1 hs2 hout
        (fun a a' hne => by push_cast; exact hbb a a' hne)
        (fun a m => by push_cast; exact hbo a m)
        (fun m m' hne => by push_cast; exact hoo m m' hne)
        hlam0 hlam1 hcomb
      push_cast; exact m)
    hst (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h; exact h

end Thomson.CapW1
