import CapCeil.CapW05Row
import CapCeil.CapW7Params
import CapCeil.CapW05WList
import CapCeil.CapW7TableWT
import CapCeil.CapW7Setup
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys51To61 : checkWSpecsZAux savedwt savedsw
    ((W.drop 51).take 10) ((wSpecs.drop 51).take 10) 51 = true := by decide +kernel
end Thomson.CapW7
