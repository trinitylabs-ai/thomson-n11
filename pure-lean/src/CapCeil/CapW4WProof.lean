import CapCeil.CapW05Row
import CapCeil.CapW4Params
import CapCeil.CapW05WList
import CapCeil.CapW4TableWT
import CapCeil.CapW4Polys0To18
import CapCeil.CapW4Polys18To36
import CapCeil.CapW4Polys36To38
import CapCeil.CapW4Polys38To39
import CapCeil.CapW4Polys39To40
import CapCeil.CapW4Polys40To44
import CapCeil.CapW4Polys44To45
import CapCeil.CapW4Polys45To46
import CapCeil.CapW4Polys46To47
import CapCeil.CapW4Polys47To51
import CapCeil.CapW4Polys51To52
import CapCeil.CapW4Polys52To53
import CapCeil.CapW4Polys53To54
import CapCeil.CapW4Polys54To65
import CapCeil.CapW4Polys65To76
import CapCeil.CapW4Polys76To94
import CapCeil.CapW4Polys94To111
import CapCeil.CapW4Setup
namespace Thomson.CapW4
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true :=
  W05WList.finish gotWT (W05WList.join (W05WList.join (W05WList.join (W05WList.join okPolys0To18 okPolys18To36) (W05WList.join okPolys36To38 okPolys38To39)) (W05WList.join (W05WList.join okPolys39To40 okPolys40To44) (W05WList.join okPolys44To45 okPolys45To46))) (W05WList.join (W05WList.join (W05WList.join okPolys46To47 okPolys47To51) (W05WList.join okPolys51To52 okPolys52To53)) (W05WList.join (W05WList.join okPolys53To54 okPolys54To65) (W05WList.join okPolys65To76 (W05WList.join okPolys76To94 okPolys94To111))))) (by rfl) (by rfl)
end Thomson.CapW4
