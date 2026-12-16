import CapCeil.CapW05Degree
import CapCeil.CapW7Setup
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg0to24 : allBlkKeysOK (supp3 sc nt) W [(13, s0), (13, s1), (13, s2), (13, s3), (13, s4), (13, s5), (13, s6), (13, s7), (13, s8), (13, s9), (7, s10), (5, s11), (6, s12), (6, s13), (28, s14), (15, s15), (21, s16), (21, s17), (21, s18), (21, s19), (21, s20), (21, s21), (21, s22), (21, s23)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(13, s0), (13, s1), (13, s2), (13, s3), (13, s4), (13, s5), (13, s6), (13, s7), (13, s8), (13, s9), (7, s10), (5, s11), (6, s12), (6, s13), (28, s14), (15, s15), (21, s16), (21, s17), (21, s18), (21, s19), (21, s20), (21, s21), (21, s22), (21, s23)]) (by decide +kernel)
end Thomson.CapW7
