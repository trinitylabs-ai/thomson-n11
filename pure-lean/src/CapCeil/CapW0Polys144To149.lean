import CapCeil.CapW05Row
import CapCeil.CapW0Params
import CapCeil.CapW05WList
import CapCeil.CapW0TableWT
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem okPolys144To149 : checkWSpecsZAux savedwt savedsw
    ((W.drop 144).take 5) ((wSpecs.drop 144).take 5) 144 = true := by decide +kernel
end Thomson.CapW0
