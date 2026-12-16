import CapCeil.CapW05Degree
import CapCeil.CapW7Setup
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg24to34 : allBlkKeysOK (supp3 sc nt) W [(50, s24), (34, s25), (22, s26), (13, s27), (34, s28), (22, s29), (34, s30), (22, s31), (34, s32), (22, s33)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(50, s24), (34, s25), (22, s26), (13, s27), (34, s28), (22, s29), (34, s30), (22, s31), (34, s32), (22, s33)]) (by decide +kernel)
end Thomson.CapW7
