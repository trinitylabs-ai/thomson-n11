import CapCeil.CapW05Row
import CapCeil.CapW2Params
import CapCeil.CapW05WList
import CapCeil.CapW2TableWT
import CapCeil.CapW2Setup
namespace Thomson.CapW2
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys54To65 : checkWSpecsZAux savedwt savedsw
    ((W.drop 54).take 11) ((wSpecs.drop 54).take 11) 54 = true := by decide +kernel
end Thomson.CapW2
