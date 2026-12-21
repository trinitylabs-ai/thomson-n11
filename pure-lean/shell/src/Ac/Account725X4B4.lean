import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_24
def v : List UV := [
  bottle 42 (prismNat% 85063219),
  bottle 42 (prismNat% 85063220),
  bottle 42 (prismNat% 85063221)]
def w : List Nat := [
  (prismNat% 85063222),
  (prismNat% 85063223),
  (prismNat% 85063224)]
def cost : Vec := Ideal.unpack 334 25 (prismNat% 85063225) ++
  Ideal.unpack 335 25 (prismNat% 85063226) ++
  Ideal.unpack 335 25 (prismNat% 85063227) ++
  Ideal.unpack 335 25 (prismNat% 85063228) ++
  Ideal.unpack 338 25 (prismNat% 85063229) ++
  Ideal.unpack 336 25 (prismNat% 85063230) ++
  Ideal.unpack 338 19 (prismNat% 85063231)
theorem matched : tests Trace725.result 4 24 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 24) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 24 27 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_24
namespace P4_27
def v : List UV := [
  bottle 36 (prismNat% 85063232),
  bottle 36 (prismNat% 85063233),
  bottle 30 (prismNat% 85063234),
  bottle 35 (prismNat% 85063235)]
def w : List Nat := [
  (prismNat% 85063236),
  (prismNat% 85063237),
  (prismNat% 85063238),
  (prismNat% 85063239)]
def cost : Vec := Ideal.unpack 342 25 (prismNat% 85063240) ++
  Ideal.unpack 335 25 (prismNat% 85063241) ++
  Ideal.unpack 333 25 (prismNat% 85063242) ++
  Ideal.unpack 335 25 (prismNat% 85063243) ++
  Ideal.unpack 335 25 (prismNat% 85063244) ++
  Ideal.unpack 335 25 (prismNat% 85063245) ++
  Ideal.unpack 335 25 (prismNat% 85063246) ++
  Ideal.unpack 336 14 (prismNat% 85063247)
theorem matched : tests Trace725.result 4 27 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 27) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 27 31 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_27
end Thomson.Radix.Fan.Pay725
