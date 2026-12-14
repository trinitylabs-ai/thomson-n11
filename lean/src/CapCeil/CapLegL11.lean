import CapCeil.CapHighDefs

/-! # Legendre addition identity, degree 11 (kernel check) (Claude, 2026-12-12) -/

namespace Thomson.CapHigh
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem add_chk_11 : nrmM (addM 11) = [] := by decide +kernel

end Thomson.CapHigh
