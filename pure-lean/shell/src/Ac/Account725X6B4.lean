import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P6_35
def v : List UV := [
  bottle 36 (prismNat% 85063565),
  bottle 36 (prismNat% 85063566),
  bottle 36 (prismNat% 85063567),
  bottle 36 (prismNat% 85063568)]
def w : List Nat := [
  (prismNat% 85063569),
  (prismNat% 85063570),
  (prismNat% 85063571),
  (prismNat% 85063572)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063573) ++
  Ideal.unpack 336 25 (prismNat% 85063574) ++
  Ideal.unpack 338 25 (prismNat% 85063575) ++
  Ideal.unpack 337 25 (prismNat% 85063576) ++
  Ideal.unpack 339 25 (prismNat% 85063577) ++
  Ideal.unpack 338 25 (prismNat% 85063578) ++
  Ideal.unpack 339 25 (prismNat% 85063579) ++
  Ideal.unpack 340 25 (prismNat% 85063580) ++
  Ideal.unpack 339 15 (prismNat% 85063581)
theorem matched : tests Trace725.result 6 35 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 35) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 35 39 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_35
namespace P6_39
def v : List UV := [
  bottle 36 (prismNat% 85063582),
  bottle 36 (prismNat% 85063583),
  bottle 30 (prismNat% 85063584),
  bottle 36 (prismNat% 85063585)]
def w : List Nat := [
  (prismNat% 85063586),
  (prismNat% 85063587),
  (prismNat% 85063588),
  (prismNat% 85063589)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063590) ++
  Ideal.unpack 336 25 (prismNat% 85063591) ++
  Ideal.unpack 338 25 (prismNat% 85063592) ++
  Ideal.unpack 338 25 (prismNat% 85063593) ++
  Ideal.unpack 340 25 (prismNat% 85063594) ++
  Ideal.unpack 340 25 (prismNat% 85063595) ++
  Ideal.unpack 341 25 (prismNat% 85063596) ++
  Ideal.unpack 340 24 (prismNat% 85063597)
theorem matched : tests Trace725.result 6 39 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 39) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 39 43 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_39
end Thomson.Radix.Fan.Pay725
