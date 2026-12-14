import CapCeil.CapHighDefs

/-! # Legendre addition identity, degree 9 (kernel check) (Claude, 2026-12-12) -/

namespace Thomson.CapHigh
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem add_chk_9 : nrmM (addM 9) = [] := by decide +kernel

end Thomson.CapHigh
