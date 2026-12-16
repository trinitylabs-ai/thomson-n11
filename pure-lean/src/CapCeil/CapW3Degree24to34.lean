import CapCeil.CapW05Degree
import CapCeil.CapW3Setup
namespace Thomson.CapW3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg24to34 : allBlkKeysOK (supp3 sc nt) W [(59, s24), (41, s25), (34, s26), (22, s27), (42, s28), (28, s29), (42, s30), (28, s31), (42, s32), (28, s33)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(59, s24), (41, s25), (34, s26), (22, s27), (42, s28), (28, s29), (42, s30), (28, s31), (42, s32), (28, s33)]) (by decide +kernel)
end Thomson.CapW3
