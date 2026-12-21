import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_12
def v : List UV := [
  bottle 35 (prismNat% 85063161),
  bottle 49 (prismNat% 85063162),
  bottle 49 (prismNat% 85063163)]
def w : List Nat := [
  (prismNat% 85063164),
  (prismNat% 85063165),
  (prismNat% 85063166)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063167) ++
  Ideal.unpack 335 25 (prismNat% 85063168) ++
  Ideal.unpack 336 25 (prismNat% 85063169) ++
  Ideal.unpack 336 25 (prismNat% 85063170) ++
  Ideal.unpack 336 25 (prismNat% 85063171) ++
  Ideal.unpack 337 25 (prismNat% 85063172) ++
  Ideal.unpack 337 25 (prismNat% 85063173) ++
  Ideal.unpack 337 25 (prismNat% 85063174) ++
  Ideal.unpack 338 25 (prismNat% 85063175) ++
  Ideal.unpack 337 15 (prismNat% 85063176)
theorem matched : tests Trace725.result 4 12 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 12) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 12 15 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_12
namespace P4_15
def v : List UV := [
  bottle 49 (prismNat% 85063177),
  bottle 49 (prismNat% 85063178),
  bottle 49 (prismNat% 85063179)]
def w : List Nat := [
  (prismNat% 85063180),
  (prismNat% 85063181),
  (prismNat% 85063182)]
def cost : Vec := Ideal.unpack 334 25 (prismNat% 85063183) ++
  Ideal.unpack 336 25 (prismNat% 85063184) ++
  Ideal.unpack 337 25 (prismNat% 85063185) ++
  Ideal.unpack 338 25 (prismNat% 85063186) ++
  Ideal.unpack 339 25 (prismNat% 85063187) ++
  Ideal.unpack 338 25 (prismNat% 85063188) ++
  Ideal.unpack 339 25 (prismNat% 85063189) ++
  Ideal.unpack 339 25 (prismNat% 85063190) ++
  Ideal.unpack 338 13 (prismNat% 85063191)
theorem matched : tests Trace725.result 4 15 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 15) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 15 18 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_15
end Thomson.Radix.Fan.Pay725
