import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P0_0
def v : List UV := [
  bottle 81 (prismNat% 85062947)]
def w : List Nat := [
  (prismNat% 85062948)]
def cost : Vec := Ideal.unpack 334 25 (prismNat% 85062949) ++
  Ideal.unpack 335 25 (prismNat% 85062950) ++
  Ideal.unpack 335 25 (prismNat% 85062951) ++
  Ideal.unpack 334 14 (prismNat% 85062952)
theorem matched : tests Trace725.result 0 0 v = true := by decide +kernel
theorem orbit : fits ((all4 0).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 0 0 1 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P0_0
end Thomson.Radix.Fan.Pay725
