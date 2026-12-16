import CapCeil.CapW05Row
import CapCeil.CapW7Params
import CapCeil.CapW05WList
import CapCeil.CapW7TableWT
import CapCeil.CapW7Polys0To18
import CapCeil.CapW7Polys18To34
import CapCeil.CapW7Polys34To36
import CapCeil.CapW7Polys36To39
import CapCeil.CapW7Polys39To42
import CapCeil.CapW7Polys42To45
import CapCeil.CapW7Polys45To48
import CapCeil.CapW7Polys48To51
import CapCeil.CapW7Polys51To61
import CapCeil.CapW7Polys61To73
import CapCeil.CapW7Setup
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem polynomials_ok : checkWSpecsZ W S_W wSpecs = true :=
  W05WList.finish gotWT (W05WList.join (W05WList.join (W05WList.join okPolys0To18 okPolys18To34) (W05WList.join okPolys34To36 (W05WList.join okPolys36To39 okPolys39To42))) (W05WList.join (W05WList.join okPolys42To45 okPolys45To48) (W05WList.join okPolys48To51 (W05WList.join okPolys51To61 okPolys61To73)))) (by rfl) (by rfl)
end Thomson.CapW7
