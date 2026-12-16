import CapCeil.CapW05Row
import CapCeil.CapW4Params
import CapCeil.CapW05WList
import CapCeil.CapW4TableWT
import CapCeil.CapW4Setup
namespace Thomson.CapW4
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys39To40 : checkWSpecsZAux savedwt savedsw
    ((W.drop 39).take 1) ((wSpecs.drop 39).take 1) 39 = true := by decide +kernel
end Thomson.CapW4
