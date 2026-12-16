import CapCeil.CapW05Row
import CapCeil.CapW0Params
import CapCeil.CapW05WList
import CapCeil.CapW0TableWT
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys53To54 : checkWSpecsZAux savedwt savedsw
    ((W.drop 53).take 1) ((wSpecs.drop 53).take 1) 53 = true := by decide +kernel
end Thomson.CapW0
