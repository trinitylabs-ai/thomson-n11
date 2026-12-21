import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P2_4
def v : List UV := [
  bottle 64 (prismNat% 85062993),
  bottle 64 (prismNat% 85062994)]
def w : List Nat := [
  (prismNat% 85062995),
  (prismNat% 85062996)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85062997) ++
  Ideal.unpack 336 25 (prismNat% 85062998) ++
  Ideal.unpack 336 25 (prismNat% 85062999) ++
  Ideal.unpack 338 25 (prismNat% 85063000) ++
  Ideal.unpack 338 17 (prismNat% 85063001)
theorem matched : tests Trace725.result 2 4 v = true := by decide +kernel
theorem orbit : fits ((all4 2).drop 4) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 4 6 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P2_4
namespace P2_6
def v : List UV := [
  bottle 56 (prismNat% 85063002),
  bottle 56 (prismNat% 85063003)]
def w : List Nat := [
  (prismNat% 85063004),
  (prismNat% 85063005)]
def cost : Vec := Ideal.unpack 337 25 (prismNat% 85063006) ++
  Ideal.unpack 334 25 (prismNat% 85063007) ++
  Ideal.unpack 334 25 (prismNat% 85063008) ++
  Ideal.unpack 335 25 (prismNat% 85063009) ++
  Ideal.unpack 336 25 (prismNat% 85063010) ++
  Ideal.unpack 335 25 (prismNat% 85063011) ++
  Ideal.unpack 335 25 (prismNat% 85063012) ++
  Ideal.unpack 335 5 0x42f921f5e1d95a2c816a8f97ed3e578212fb251b1dc58f41e6033c57a3ae4819c98084fe332a81801a045001f6eef4b2ce86fd3607f5b426f006c8ab9a6ba9188af251ee45471d36c2a2f3fcdbe2f93b6800340014007dbbbd2cb3a1bf4d81fd6d09bc01b22ae69aea4622bc947b9151c74db0a8bcff36f8be4eda00662885f243ebc3b2b45902d51f2fda7caf0425f64a363b8b1e83cc0678af475c9033930109fc66550300cc205001f6eef4b2ce86fd3607f5b426f006c8ab9a6ba9188af251ee45471d36c2a2f3fcdbe2f93b6801929
theorem matched : tests Trace725.result 2 6 v = true := by decide +kernel
theorem orbit : fits ((all4 2).drop 6) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 6 8 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P2_6
end Thomson.Radix.Fan.Pay725
