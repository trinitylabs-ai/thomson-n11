import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P2_0
def v : List UV := [
  bottle 64 (prismNat% 85062969),
  bottle 64 (prismNat% 85062970)]
def w : List Nat := [
  (prismNat% 85062971),
  (prismNat% 85062972)]
def cost : Vec := Ideal.unpack 337 25 (prismNat% 85062973) ++
  Ideal.unpack 336 25 (prismNat% 85062974) ++
  Ideal.unpack 337 25 (prismNat% 85062975) ++
  Ideal.unpack 337 25 (prismNat% 85062976) ++
  Ideal.unpack 337 25 (prismNat% 85062977) ++
  Ideal.unpack 338 25 (prismNat% 85062978) ++
  Ideal.unpack 338 25 (prismNat% 85062979) ++
  Ideal.unpack 336 24 (prismNat% 85062980)
theorem matched : tests Trace725.result 2 0 v = true := by decide +kernel
theorem orbit : fits ((all4 2).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 0 2 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P2_0
namespace P2_2
def v : List UV := [
  bottle 56 (prismNat% 85062981),
  bottle 64 (prismNat% 85062982)]
def w : List Nat := [
  (prismNat% 85062983),
  (prismNat% 85062984)]
def cost : Vec := Ideal.unpack 337 25 (prismNat% 85062985) ++
  Ideal.unpack 335 25 (prismNat% 85062986) ++
  Ideal.unpack 335 25 (prismNat% 85062987) ++
  Ideal.unpack 337 25 (prismNat% 85062988) ++
  Ideal.unpack 336 25 (prismNat% 85062989) ++
  Ideal.unpack 336 25 (prismNat% 85062990) ++
  Ideal.unpack 337 25 (prismNat% 85062991) ++
  Ideal.unpack 336 20 (prismNat% 85062992)
theorem matched : tests Trace725.result 2 2 v = true := by decide +kernel
theorem orbit : fits ((all4 2).drop 2) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 2 4 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P2_2
end Thomson.Radix.Fan.Pay725
