import CapCeil.CapW05Row
import CapCeil.CapW0Params
import CapCeil.CapW05WList
import CapCeil.CapW0TableWT
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys140To144 : checkWSpecsZAux savedwt savedsw
    ((W.drop 140).take 4) ((wSpecs.drop 140).take 4) 140 = true := by decide +kernel
end Thomson.CapW0
