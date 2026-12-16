import CapCeil.CapW05Row
import CapCeil.CapW2Params
import CapCeil.CapW05WList
import CapCeil.CapW2TableWT
import CapCeil.CapW2Polys0To18
import CapCeil.CapW2Polys18To36
import CapCeil.CapW2Polys36To38
import CapCeil.CapW2Polys38To39
import CapCeil.CapW2Polys39To40
import CapCeil.CapW2Polys40To44
import CapCeil.CapW2Polys44To45
import CapCeil.CapW2Polys45To46
import CapCeil.CapW2Polys46To47
import CapCeil.CapW2Polys47To51
import CapCeil.CapW2Polys51To52
import CapCeil.CapW2Polys52To53
import CapCeil.CapW2Polys53To54
import CapCeil.CapW2Polys54To65
import CapCeil.CapW2Polys65To76
import CapCeil.CapW2Polys76To94
import CapCeil.CapW2Polys94To112
import CapCeil.CapW2Polys112To116
import CapCeil.CapW2Polys116To121
import CapCeil.CapW2Polys121To126
import CapCeil.CapW2Polys126To131
import CapCeil.CapW2Polys131To136
import CapCeil.CapW2Polys136To139
import CapCeil.CapW2Polys139To141
import CapCeil.CapW2Polys141To143
import CapCeil.CapW2Polys143To144
import CapCeil.CapW2Setup
namespace Thomson.CapW2
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true :=
  W05WList.finish gotWT (W05WList.join (W05WList.join (W05WList.join (W05WList.join okPolys0To18 (W05WList.join okPolys18To36 okPolys36To38)) (W05WList.join okPolys38To39 (W05WList.join okPolys39To40 okPolys40To44))) (W05WList.join (W05WList.join okPolys44To45 (W05WList.join okPolys45To46 okPolys46To47)) (W05WList.join (W05WList.join okPolys47To51 okPolys51To52) (W05WList.join okPolys52To53 okPolys53To54)))) (W05WList.join (W05WList.join (W05WList.join okPolys54To65 (W05WList.join okPolys65To76 okPolys76To94)) (W05WList.join okPolys94To112 (W05WList.join okPolys112To116 okPolys116To121))) (W05WList.join (W05WList.join okPolys121To126 (W05WList.join okPolys126To131 okPolys131To136)) (W05WList.join (W05WList.join okPolys136To139 okPolys139To141) (W05WList.join okPolys141To143 okPolys143To144))))) (by rfl) (by rfl)
end Thomson.CapW2
