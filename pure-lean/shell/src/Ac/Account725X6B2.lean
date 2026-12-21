import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P6_17
def v : List UV := [
  bottle 24 (prismNat% 85063495),
  bottle 18 (prismNat% 85063496),
  bottle 36 (prismNat% 85063497),
  bottle 36 (prismNat% 85063498),
  bottle 36 (prismNat% 85063499)]
def w : List Nat := [
  0x396a20d94012d943b0d91460b61320b62b200172003948c0d92bd2d93020d90cc0b60c30b61d20014e80393090391d70d92210d907b0b60780b61320013490391fe0391330d915e0d90490b60480b60c30012240394ed0d92c82d92de0d90d70b60c30b61d200954503934d0d91dd2d91fe0d90810b60780b61320093940392270391372d915e0d904b0b60480b60c300925d03915e0390c40d90ee0d90290b60280b60780011810393980d91e82d91e80d908c0b60780b61320093b40392600d913d2d91480d90510b60480b60c30092710391830390c82d90d90d902b0b60280b607800918c0390ee0390792d908e0d90170b60160b60480090f11b92600d91482d913d2d90510b60480b60c30d92710b91910d90ce2d90ce0d90310b60280b60780091a10b90f403907d2d90830d90190b60160b60480090fd0b908e0390492d90530d900c0b600b0b60280090921b91830d90d92d90c82d902b0b60280b60780d918c1b90f40d90832d907d2d90190b60160b60480d90fd0b909503904d2d904d0d900e0b600b0b602800909b0b90530390292d902d0d90060b60050b60160090561b90ee0d908e6d90792d90170b60160b60480d90f11b908e0d90536d90492d900c0b600b0b60280d90921b905303902d6d90292d90060b60050b60160d90560b902d0390176d90170d90030b60020b600b01902e,
  0x394d30d92b52d943b0d907b0b60780b62b20094d503933f0d91d32d93020d90490b60480b61d20093400392210091320d92210090280b60280b61320012210b934d0d91d52d92de0d904b0b60480b61d20093500b92270d91332d91fe0d90290b60280b61320092280b915e0090c32d915e0090160b60160b60c300915e0b92370d91352d91e80d902b0b60280b613200923a0b91650d90c42d91480d90170b60160b60c30091660b90d90090782d90d900900b0b600b0b60780090d91b91650d90c62d913d0d90190b60160b60c30d91700b90e00d90792d90ce0d900c0b600b0b60780090e10b90830090482d90830090050b60050b60480090831b90d90d907b2d90c80d900e0b600b0b60780d90de1b90830d90492d907d0d90060b60050b60480190860b904d0090282d904d0090020b60020b602800904d1b90810d904b6d90792d90060b60050b60480d90821b904b0d90296d90490d90030b60020b602801904c1b90290090166d90290090010b60010b6016019029,
  (prismNat% 85063500),
  (prismNat% 85063501),
  (prismNat% 85063502)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063503) ++
  Ideal.unpack 337 25 (prismNat% 85063504) ++
  Ideal.unpack 338 25 (prismNat% 85063505) ++
  Ideal.unpack 338 25 (prismNat% 85063506) ++
  Ideal.unpack 339 25 (prismNat% 85063507) ++
  Ideal.unpack 339 25 (prismNat% 85063508) ++
  Ideal.unpack 338 25 (prismNat% 85063509) ++
  Ideal.unpack 340 25 (prismNat% 85063510) ++
  Ideal.unpack 341 25 (prismNat% 85063511) ++
  Ideal.unpack 341 25 (prismNat% 85063512)
theorem matched : tests Trace725.result 6 17 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 17) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 17 22 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_17
namespace P6_22
def v : List UV := [
  bottle 36 (prismNat% 85063513),
  bottle 30 (prismNat% 85063514),
  bottle 36 (prismNat% 85063515),
  bottle 36 (prismNat% 85063516)]
def w : List Nat := [
  (prismNat% 85063517),
  (prismNat% 85063518),
  (prismNat% 85063519),
  (prismNat% 85063520)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063521) ++
  Ideal.unpack 337 25 (prismNat% 85063522) ++
  Ideal.unpack 338 25 (prismNat% 85063523) ++
  Ideal.unpack 339 25 (prismNat% 85063524) ++
  Ideal.unpack 339 25 (prismNat% 85063525) ++
  Ideal.unpack 338 25 (prismNat% 85063526) ++
  Ideal.unpack 341 25 (prismNat% 85063527) ++
  Ideal.unpack 341 25 (prismNat% 85063528) ++
  Ideal.unpack 341 25 (prismNat% 85063529) ++
  Ideal.unpack 339 13 (prismNat% 85063530)
theorem matched : tests Trace725.result 6 22 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 22) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 22 26 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_22
end Thomson.Radix.Fan.Pay725
