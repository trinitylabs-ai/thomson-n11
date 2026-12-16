import CapCeil.CapW05Row
import CapCeil.CapW5Params
import CapCeil.CapW05Pack
import CapCeil.CapW5TableUni
import CapCeil.CapW5TableWT
import CapCeil.CapW5Setup
namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nnRows : List RowZ := []
theorem gotNN : evalSpecNNsZ sc nt (max sc.maxd (2*sc.h)) S_uni D_w D_row
  savedch saveduni savedwt savedsw specNNs [] = some nnRows := by decide +kernel
theorem gotGuard : W05Add.guard sc nt W S_W D_w D_row D_lim cert.obj cert.lim = true := by decide +kernel
end Thomson.CapW5
