import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P3_0
def v : List UV := [
  bottle 49 (prismNat% 85063023),
  bottle 49 (prismNat% 85063024),
  bottle 42 (prismNat% 85063025)]
def w : List Nat := [
  (prismNat% 85063026),
  (prismNat% 85063027),
  (prismNat% 85063028)]
def cost : Vec := Ideal.unpack 336 25 (prismNat% 85063029) ++
  Ideal.unpack 336 25 (prismNat% 85063030) ++
  Ideal.unpack 336 25 (prismNat% 85063031) ++
  Ideal.unpack 337 25 (prismNat% 85063032) ++
  Ideal.unpack 338 25 (prismNat% 85063033) ++
  Ideal.unpack 338 25 (prismNat% 85063034) ++
  Ideal.unpack 337 25 (prismNat% 85063035) ++
  Ideal.unpack 335 5 0x78f85c3c4466e047e4592f3cbf27df468c00100f5f889fbe8ba21c3f0e581397f4fdeadabb4b7fa01aa1d8f5c0d0cf26b1c913c81af94a618c0d5784207150c853d43386ec7bf7c1b33d7a5bd1ffde3fe4001526363d703433c9ac7244f206be5298630355e1081c543214f50ce1bb1efdf06ccf5e96f47ff78ff900283878f85c3c4466e047e4592f3cbf27df468c00100f5f889fbe8ba21c3f0e581397f4fdeadabb4b7fa0cc50f1f0b87888cdc08fc8b25e797e4fbe8d1800201ebf113f7d1744387e1cb0272fe9fbd5b57696ff4192b
theorem matched : tests Trace725.result 3 0 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 0 3 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_0
namespace P3_3
def v : List UV := [
  bottle 35 (prismNat% 85063036),
  bottle 49 (prismNat% 85063037),
  bottle 49 (prismNat% 85063038)]
def w : List Nat := [
  (prismNat% 85063039),
  (prismNat% 85063040),
  (prismNat% 85063041)]
def cost : Vec := Ideal.unpack 334 25 (prismNat% 85063042) ++
  Ideal.unpack 336 25 (prismNat% 85063043) ++
  Ideal.unpack 339 25 (prismNat% 85063044) ++
  Ideal.unpack 339 25 (prismNat% 85063045) ++
  Ideal.unpack 337 25 (prismNat% 85063046) ++
  Ideal.unpack 339 25 (prismNat% 85063047) ++
  Ideal.unpack 339 25 (prismNat% 85063048) ++
  Ideal.unpack 339 25 (prismNat% 85063049) ++
  Ideal.unpack 335 1 0x5450037f4f4ebf27519a42c9f03c94c1bed6c3f69a0a2e8d7892b42709bb531ab28f3a5ab5aaa6401aa7
theorem matched : tests Trace725.result 3 3 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 3) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 3 6 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_3
end Thomson.Radix.Fan.Pay725
