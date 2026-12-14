import CapCeil.Cap7Data
import CapCeil.DC2Fast

/-! # w7: the dual certificate check (native_decide via stack-safe DC2Fast; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_tr_ok : checkTR cert = true := by native_decide
theorem cert_ok : check cert = true := check_of_checkTR cert cert_tr_ok

end Thomson.Cap7
