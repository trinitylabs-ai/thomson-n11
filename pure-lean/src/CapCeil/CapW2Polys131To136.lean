import CapCeil.CapW05Row
import CapCeil.CapW2Params
import CapCeil.CapW05WList
import CapCeil.CapW2TableWT
import CapCeil.CapW2Setup
namespace Thomson.CapW2
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys131To136 : checkWSpecsZAux savedwt savedsw
    ((W.drop 131).take 5) ((wSpecs.drop 131).take 5) 131 = true := by decide +kernel
end Thomson.CapW2
