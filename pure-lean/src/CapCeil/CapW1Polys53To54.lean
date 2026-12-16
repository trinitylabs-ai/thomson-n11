import CapCeil.CapW05Row
import CapCeil.CapW1Params
import CapCeil.CapW05WList
import CapCeil.CapW1TableWT
import CapCeil.CapW1Setup
namespace Thomson.CapW1
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys53To54 : checkWSpecsZAux savedwt savedsw
    ((W.drop 53).take 1) ((wSpecs.drop 53).take 1) 53 = true := by decide +kernel
end Thomson.CapW1
