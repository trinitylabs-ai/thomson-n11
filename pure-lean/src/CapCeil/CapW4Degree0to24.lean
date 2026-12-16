import CapCeil.CapW05Degree
import CapCeil.CapW4Setup
namespace Thomson.CapW4
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg0to24 : allBlkKeysOK (supp3 sc nt) W [(17, s0), (17, s1), (17, s2), (17, s3), (17, s4), (17, s5), (17, s6), (17, s7), (17, s8), (17, s9), (8, s10), (6, s11), (7, s12), (7, s13), (36, s14), (21, s15), (28, s16), (28, s17), (28, s18), (28, s19), (28, s20), (28, s21), (28, s22), (28, s23)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(17, s0), (17, s1), (17, s2), (17, s3), (17, s4), (17, s5), (17, s6), (17, s7), (17, s8), (17, s9), (8, s10), (6, s11), (7, s12), (7, s13), (36, s14), (21, s15), (28, s16), (28, s17), (28, s18), (28, s19), (28, s20), (28, s21), (28, s22), (28, s23)]) (by decide +kernel)
end Thomson.CapW4
