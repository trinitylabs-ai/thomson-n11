import CapCeil.CapW05Row
import CapCeil.CapW3Params
import CapCeil.CapW05WList
import CapCeil.CapW3TableWT
import CapCeil.CapW3Setup
namespace Thomson.CapW3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys47To51 : checkWSpecsZAux savedwt savedsw
    ((W.drop 47).take 4) ((wSpecs.drop 47).take 4) 47 = true := by decide +kernel
end Thomson.CapW3
