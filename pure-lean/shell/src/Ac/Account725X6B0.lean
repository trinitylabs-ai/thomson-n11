import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P6_0
def v : List UV := [
  bottle 36 (prismNat% 85063424),
  bottle 36 (prismNat% 85063425),
  bottle 36 (prismNat% 85063426),
  bottle 36 (prismNat% 85063427)]
def w : List Nat := [
  (prismNat% 85063428),
  (prismNat% 85063429),
  (prismNat% 85063430),
  (prismNat% 85063431)]
def cost : Vec := Ideal.unpack 343 25 (prismNat% 85063432) ++
  Ideal.unpack 336 25 (prismNat% 85063433) ++
  Ideal.unpack 337 25 (prismNat% 85063434) ++
  Ideal.unpack 337 25 (prismNat% 85063435) ++
  Ideal.unpack 338 25 (prismNat% 85063436) ++
  Ideal.unpack 337 25 (prismNat% 85063437) ++
  Ideal.unpack 338 25 (prismNat% 85063438) ++
  Ideal.unpack 338 25 (prismNat% 85063439) ++
  Ideal.unpack 338 25 (prismNat% 85063440) ++
  Ideal.unpack 337 24 (prismNat% 85063441)
theorem matched : tests Trace725.result 6 0 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 0 4 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_0
namespace P6_4
def v : List UV := [
  bottle 30 (prismNat% 85063442),
  bottle 24 (prismNat% 85063443),
  bottle 18 (prismNat% 85063444),
  bottle 36 (prismNat% 85063445),
  bottle 36 (prismNat% 85063446)]
def w : List Nat := [
  (prismNat% 85063447),
  0x396840d95a52d94150d90d70b60c30b63eb0096fa03947c0d93f62d92dc0d90810b60780b62b20094d10393020392b72d91fc0d904b0b60480b61d200933e0391fc0391d30d915c0d90290b60280b61320012200394d30d94012d92c60d908c0b60780b62b20094e903933f0d92bd2d91e60d90510b60480b61d200934a0392210391d72d91460d902b0b60280b613200922503915c0391332d90d70d90170b60160b60c300915d0b934d0d92c82d91db2d90510b60480b61d20093650b92270d91dd2d913b0d90310b60280b61320092340b915e0391372d90cc0d90190b60160b60c30091630b90d70390c42d90810d900c0b600b0b60780090d80b92370d91e82d91352d902b0b60280b61320d923a0b91650d913d2d90c62d90190b60160b60c30091700b90d90390c82d907b0d900e0b600b0b60780090de0b90810390792d904b0d90060b60050b60480090821b91650d91482d90c42d90170b60160b60c30d91660b90e00d90ce2d90792d900c0b600b0b60780d90e10b908303907d2d90492d90060b60050b60480390860b904b0390492d90290d90030b60020b602800904c1b90d90d90d90b60780b600b0b600b0b60780d90d91b90830d90830b60480b60050b60050b60480d90830b904d03904d0b60280b60020b60020b602803904d0b90290390290b60160b60010b60010b6016039029,
  0xb947c0d93ee2d94150d904b0b60480b63eb00947f0b93020d92b32d92dc0d90290b60280b62b20093030b91fc0091d22d91fc0090160b60160b61d20091fc0b93090d92b52d92c60d902b0b60280b62b200930c0b91fe0d91d32d91e60d90170b60160b61d20091ff0b91460091322d914600900b0b600b0b61320091460b92050d91d52d91db0d90190b60160b61d20092080b91480d91332d913b0d900c0b600b0b61320091490b90cc0090c32d90cc0090050b60050b60c30090cc0b914f0d91352d91350d900e0b600b0b61320091520b90ce0d90c42d90c60d90060b60050b60c30090cf0b907b0090782d907b0090020b60020b607800907b1b90ce0d90c62d90c42d90060b60050b60c30d90cf0b907d0d90792d90790d90030b60020b607800907e0b90490090482d90490090010b60010b60480090491b907b0d907b0b60780b60020b60020b60780d907b1b90490d90490b60480b60010b60010b60480d904902d0280090280b60280000000000000b6028009028,
  (prismNat% 85063448),
  (prismNat% 85063449)]
def cost : Vec := Ideal.unpack 343 25 (prismNat% 85063450) ++
  Ideal.unpack 337 25 (prismNat% 85063451) ++
  Ideal.unpack 337 25 (prismNat% 85063452) ++
  Ideal.unpack 337 25 (prismNat% 85063453) ++
  Ideal.unpack 337 25 (prismNat% 85063454) ++
  Ideal.unpack 339 25 (prismNat% 85063455) ++
  Ideal.unpack 338 25 (prismNat% 85063456) ++
  Ideal.unpack 339 25 (prismNat% 85063457) ++
  Ideal.unpack 337 14 (prismNat% 85063458)
theorem matched : tests Trace725.result 6 4 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 4) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 4 9 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_4
end Thomson.Radix.Fan.Pay725
