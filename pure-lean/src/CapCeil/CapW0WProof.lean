import CapCeil.CapW05Row
import CapCeil.CapW0Params
import CapCeil.CapW05WList
import CapCeil.CapW0TableWT
import CapCeil.CapW0Polys0To18
import CapCeil.CapW0Polys18To36
import CapCeil.CapW0Polys36To38
import CapCeil.CapW0Polys38To39
import CapCeil.CapW0Polys39To40
import CapCeil.CapW0Polys40To44
import CapCeil.CapW0Polys44To45
import CapCeil.CapW0Polys45To46
import CapCeil.CapW0Polys46To47
import CapCeil.CapW0Polys47To51
import CapCeil.CapW0Polys51To52
import CapCeil.CapW0Polys52To53
import CapCeil.CapW0Polys53To54
import CapCeil.CapW0Polys54To58
import CapCeil.CapW0Polys58To62
import CapCeil.CapW0Polys62To66
import CapCeil.CapW0Polys66To69
import CapCeil.CapW0Polys69To73
import CapCeil.CapW0Polys73To77
import CapCeil.CapW0Polys77To81
import CapCeil.CapW0Polys81To84
import CapCeil.CapW0Polys84To88
import CapCeil.CapW0Polys88To103
import CapCeil.CapW0Polys103To121
import CapCeil.CapW0Polys121To130
import CapCeil.CapW0Polys130To135
import CapCeil.CapW0Polys135To140
import CapCeil.CapW0Polys140To144
import CapCeil.CapW0Polys144To149
import CapCeil.CapW0Polys149To154
import CapCeil.CapW0Polys154To156
import CapCeil.CapW0Polys156To158
import CapCeil.CapW0Polys158To160
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true :=
  W05WList.finish gotWT (W05WList.join (W05WList.join (W05WList.join (W05WList.join (W05WList.join okPolys0To18 okPolys18To36) (W05WList.join okPolys36To38 okPolys38To39)) (W05WList.join (W05WList.join okPolys39To40 okPolys40To44) (W05WList.join okPolys44To45 okPolys45To46))) (W05WList.join (W05WList.join (W05WList.join okPolys46To47 okPolys47To51) (W05WList.join okPolys51To52 okPolys52To53)) (W05WList.join (W05WList.join okPolys53To54 okPolys54To58) (W05WList.join okPolys58To62 okPolys62To66)))) (W05WList.join (W05WList.join (W05WList.join (W05WList.join okPolys66To69 okPolys69To73) (W05WList.join okPolys73To77 okPolys77To81)) (W05WList.join (W05WList.join okPolys81To84 okPolys84To88) (W05WList.join okPolys88To103 okPolys103To121))) (W05WList.join (W05WList.join (W05WList.join okPolys121To130 okPolys130To135) (W05WList.join okPolys135To140 okPolys140To144)) (W05WList.join (W05WList.join okPolys144To149 okPolys149To154) (W05WList.join okPolys154To156 (W05WList.join okPolys156To158 okPolys158To160)))))) (by rfl) (by rfl)
end Thomson.CapW0
