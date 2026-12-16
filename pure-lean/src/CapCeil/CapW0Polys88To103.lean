import CapCeil.CapW05Row
import CapCeil.CapW0Params
import CapCeil.CapW05WList
import CapCeil.CapW0TableWT
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys88To103 : checkWSpecsZAux savedwt savedsw
    ((W.drop 88).take 15) ((wSpecs.drop 88).take 15) 88 = true := by decide +kernel
end Thomson.CapW0
