import CapCeil.CapW05Row
import CapCeil.CapW3Params
import CapCeil.CapW05WList
import CapCeil.CapW3TableWT
import CapCeil.CapW3Polys0To18
import CapCeil.CapW3Polys18To36
import CapCeil.CapW3Polys36To38
import CapCeil.CapW3Polys38To39
import CapCeil.CapW3Polys39To40
import CapCeil.CapW3Polys40To44
import CapCeil.CapW3Polys44To45
import CapCeil.CapW3Polys45To46
import CapCeil.CapW3Polys46To47
import CapCeil.CapW3Polys47To51
import CapCeil.CapW3Polys51To52
import CapCeil.CapW3Polys52To53
import CapCeil.CapW3Polys53To54
import CapCeil.CapW3Polys54To65
import CapCeil.CapW3Polys65To76
import CapCeil.CapW3Polys76To94
import CapCeil.CapW3Polys94To111
import CapCeil.CapW3Setup
namespace Thomson.CapW3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true :=
  W05WList.finish gotWT (W05WList.join (W05WList.join (W05WList.join (W05WList.join okPolys0To18 okPolys18To36) (W05WList.join okPolys36To38 okPolys38To39)) (W05WList.join (W05WList.join okPolys39To40 okPolys40To44) (W05WList.join okPolys44To45 okPolys45To46))) (W05WList.join (W05WList.join (W05WList.join okPolys46To47 okPolys47To51) (W05WList.join okPolys51To52 okPolys52To53)) (W05WList.join (W05WList.join okPolys53To54 okPolys54To65) (W05WList.join okPolys65To76 (W05WList.join okPolys76To94 okPolys94To111))))) (by rfl) (by rfl)
end Thomson.CapW3
