import CapCeil.CapW5Setup
namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part0to4 : allKeysFast (supp3 sc nt) W [(13, s0), (13, s1), (13, s2), (13, s3)] [] = true := by decide +kernel
end Thomson.CapW5
