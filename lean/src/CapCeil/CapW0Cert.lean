import CapCeil.CapW0Data
import CapCeil.DC2Fast

/-! # w0: dual certificate check (`native_decide`) -/

namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_tr_ok : checkTR cert = true := by native_decide
theorem cert_ok : check cert = true := check_of_checkTR cert cert_tr_ok

end Thomson.CapW0
