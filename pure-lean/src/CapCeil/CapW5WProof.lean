import CapCeil.CapW5Setup
namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true := by decide +kernel
end Thomson.CapW5
