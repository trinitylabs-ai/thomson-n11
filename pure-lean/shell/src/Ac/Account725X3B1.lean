import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P3_6
def v : List UV := [
  bottle 42 (prismNat% 85063050),
  bottle 49 (prismNat% 85063051),
  bottle 42 (prismNat% 85063052)]
def w : List Nat := [
  (prismNat% 85063053),
  (prismNat% 85063054),
  (prismNat% 85063055)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063056) ++
  Ideal.unpack 337 25 (prismNat% 85063057) ++
  Ideal.unpack 338 25 (prismNat% 85063058) ++
  Ideal.unpack 338 25 (prismNat% 85063059) ++
  Ideal.unpack 338 25 (prismNat% 85063060) ++
  Ideal.unpack 338 23 (prismNat% 85063061)
theorem matched : tests Trace725.result 3 6 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 6) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 6 9 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_6
namespace P3_9
def v : List UV := [
  bottle 35 (prismNat% 85063062),
  bottle 42 (prismNat% 85063063),
  bottle 42 (prismNat% 85063064)]
def w : List Nat := [
  (prismNat% 85063065),
  (prismNat% 85063066),
  (prismNat% 85063067)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063068) ++
  Ideal.unpack 336 25 (prismNat% 85063069) ++
  Ideal.unpack 337 25 (prismNat% 85063070) ++
  Ideal.unpack 336 25 (prismNat% 85063071) ++
  Ideal.unpack 338 25 (prismNat% 85063072) ++
  Ideal.unpack 338 25 (prismNat% 85063073) ++
  Ideal.unpack 336 15 (prismNat% 85063074)
theorem matched : tests Trace725.result 3 9 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 9) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 9 12 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_9
end Thomson.Radix.Fan.Pay725
