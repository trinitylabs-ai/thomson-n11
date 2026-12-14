import CapCeil.CapHighDefs

/-! # High-dot cap window, part 4: kernel checks of the certificate (Claude, 2026-12-12) -/

namespace Thomson.CapHigh
open Thomson.Sem Thomson.Recip
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mf_sq : ∀ k < 5, sqOK (mfL.getD k []) = true := by decide +kernel
theorem sos_sq : ∀ s < 5, sqOK (sosL.getD s []) = true := by decide +kernel
theorem lam_nonneg : ∀ i < 8, 0 ≤ lamL.getD i 0 := by decide +kernel
theorem d_pos : (∀ k < 5, 0 < mfD.getD k 1) ∧ ∀ s < 5, 0 < sosD.getD s 1 := by decide +kernel
theorem wA_nonneg : ∀ l < 9, ∀ m < l + 1, 0 ≤ wA l m := by decide +kernel
theorem leg_one : ∀ l < 9, (legC l).sum = 1 := by decide +kernel
theorem add_chk : ∀ l < 9, nrmM (addM l) = [] := by decide +kernel
theorem kcov : coverOK (PyL qL) 0 2 kCells = true := by decide +kernel
theorem hcov : coverOK (PyL qsL) 0 yupQ hCells = true := by decide +kernel
theorem yup_ok : 2 - 2 * (1023 / 1250 : ℚ) ≤ yupQ ^ 2 ∧ 0 ≤ yupQ := by decide +kernel
theorem arith_ok : 40596450508190617 / 1000000000000000 + 1 / 1000000 ≤
    55 / 3 * (CQ - errQ) - 11 / 2 * lamL.sum + gapQ := by decide +kernel
theorem triple_chk : l1M (nrmM LHS) ≤ errQ := by decide +kernel

end Thomson.CapHigh
