import CapCeil.CapW05Row
import CapCeil.CapW6Params
import CapCeil.CapW05WList
import CapCeil.CapW6TableWT
import CapCeil.CapW6Setup
namespace Thomson.CapW6
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys61To73 : checkWSpecsZAux savedwt savedsw
    ((W.drop 61).take 12) ((wSpecs.drop 61).take 12) 61 = true := by decide +kernel
end Thomson.CapW6
