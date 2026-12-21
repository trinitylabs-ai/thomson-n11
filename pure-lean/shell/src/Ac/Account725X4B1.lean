import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_6
def v : List UV := [
  bottle 49 (prismNat% 85063131),
  bottle 49 (prismNat% 85063132),
  bottle 42 (prismNat% 85063133)]
def w : List Nat := [
  (prismNat% 85063134),
  (prismNat% 85063135),
  (prismNat% 85063136)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063137) ++
  Ideal.unpack 337 25 (prismNat% 85063138) ++
  Ideal.unpack 338 25 (prismNat% 85063139) ++
  Ideal.unpack 338 25 (prismNat% 85063140) ++
  Ideal.unpack 337 25 (prismNat% 85063141) ++
  Ideal.unpack 337 25 (prismNat% 85063142) ++
  Ideal.unpack 338 25 (prismNat% 85063143) ++
  Ideal.unpack 339 25 (prismNat% 85063144) ++
  Ideal.unpack 338 25 (prismNat% 85063145) ++
  Ideal.unpack 337 1 0x15f484f0a0a99eab13ccf65f298f1e42215d9ef18355b53df6572c0ce19d04be43e65a32f6e6eec000e68
theorem matched : tests Trace725.result 4 6 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 6) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 6 9 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_6
namespace P4_9
def v : List UV := [
  bottle 49 (prismNat% 85063146),
  bottle 49 (prismNat% 85063147),
  bottle 42 (prismNat% 85063148)]
def w : List Nat := [
  (prismNat% 85063149),
  (prismNat% 85063150),
  (prismNat% 85063151)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063152) ++
  Ideal.unpack 336 25 (prismNat% 85063153) ++
  Ideal.unpack 336 25 (prismNat% 85063154) ++
  Ideal.unpack 336 25 (prismNat% 85063155) ++
  Ideal.unpack 337 25 (prismNat% 85063156) ++
  Ideal.unpack 337 25 (prismNat% 85063157) ++
  Ideal.unpack 337 25 (prismNat% 85063158) ++
  Ideal.unpack 339 25 (prismNat% 85063159) ++
  Ideal.unpack 338 25 (prismNat% 85063160) ++
  Ideal.unpack 337 3 0x57d213c282a67aac4f33d97ca63c790885767bc60d56d4f7d95cb033867412f90f9968cbdb9bbb00039a0add52c5fb7ea8e3997700a9d94e8d1481eb136711bcaf595d28f7c171e1a6021c6d4440b63faabc03cb62be909e141533d562799ecbe531e3c8442bb3de306ab6a7becae5819c33a097c87ccb465edcddd800c67
theorem matched : tests Trace725.result 4 9 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 9) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 9 12 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_9
end Thomson.Radix.Fan.Pay725
