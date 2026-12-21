import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P6_9
def v : List UV := [
  bottle 36 (prismNat% 85063459),
  bottle 36 (prismNat% 85063460),
  bottle 30 (prismNat% 85063461),
  bottle 24 (prismNat% 85063462)]
def w : List Nat := [
  (prismNat% 85063463),
  (prismNat% 85063464),
  (prismNat% 85063465),
  0x394d30d95a32d95dd0d90d90b60780b658f00970303933f0d93f42d94390d90830b60480b63eb0094d80392210d92b50d930003904d0b60280b62b200134203915c0d91d30d91fc0390290b60160b61d20012220b934d0d93ff2d94150d908e0b60480b63eb0094f80b92270d92bb2d92dc0d90530b60280b62b20093540b915e0d91d52d91fc03902d0b60160b61d200922b0b90d70d91330d915c0390170b600b0b61320091600b92370d92c62d92c60d905d0b60280b62b20093700b91650d91db2d91e60d90330b60160b61d200923e0b90d90d91352d914603901b0b600b0b61320091690b90810d90c42d90d703900c0b60050b60c30090db1b91650d91e62d91db2d90330b60160b61d20d923e0b90e00d913b2d913b0d90200b600b0b61320091760b90830d90c62d90cc0390100b60050b60c30090e40b904b0d90792d90810390060b60020b60780090851b90d90d91462d91352d901b0b600b0b61320d91691b90830d90cc2d90c62d90100b60050b60c30d90e40b904d0d907b2d907b0390090b60020b60780090890b90290d90492d904b0390030b60010b604800904f1b90810d90d72d90c46d900c0b60050b60c30d90db1b904b0d90812d90796d90060b60020b60780d90851b90290d904b2d90491b90030b60010b60480d904f02d0160d90292d902902d0010000000b602800902a]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063466) ++
  Ideal.unpack 336 25 (prismNat% 85063467) ++
  Ideal.unpack 337 25 (prismNat% 85063468) ++
  Ideal.unpack 338 25 (prismNat% 85063469) ++
  Ideal.unpack 339 25 (prismNat% 85063470) ++
  Ideal.unpack 336 25 (prismNat% 85063471) ++
  Ideal.unpack 339 25 (prismNat% 85063472) ++
  Ideal.unpack 338 25 (prismNat% 85063473) ++
  Ideal.unpack 340 25 (prismNat% 85063474) ++
  Ideal.unpack 339 25 (prismNat% 85063475) ++
  Ideal.unpack 337 2 0x2f3ab0dc5e9954afaface289943bf9b476fd809ca4e677d43743e9c994f63192d829821c7a5f799003deaf389c9f4c4d4ded7646b1393a7623cbddccb7e78f2a787b77ebdc15495bb84a172746a4d028a64801ef2
theorem matched : tests Trace725.result 6 9 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 9) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 9 13 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_9
namespace P6_13
def v : List UV := [
  bottle 36 (prismNat% 85063476),
  bottle 36 (prismNat% 85063477),
  bottle 36 (prismNat% 85063478),
  bottle 30 (prismNat% 85063479)]
def w : List Nat := [
  (prismNat% 85063480),
  (prismNat% 85063481),
  (prismNat% 85063482),
  (prismNat% 85063483)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063484) ++
  Ideal.unpack 336 25 (prismNat% 85063485) ++
  Ideal.unpack 337 25 (prismNat% 85063486) ++
  Ideal.unpack 337 25 (prismNat% 85063487) ++
  Ideal.unpack 338 25 (prismNat% 85063488) ++
  Ideal.unpack 338 25 (prismNat% 85063489) ++
  Ideal.unpack 338 25 (prismNat% 85063490) ++
  Ideal.unpack 338 25 (prismNat% 85063491) ++
  Ideal.unpack 339 25 (prismNat% 85063492) ++
  Ideal.unpack 339 25 (prismNat% 85063493) ++
  Ideal.unpack 338 16 (prismNat% 85063494)
theorem matched : tests Trace725.result 6 13 v = true := by decide +kernel
theorem orbit : fits ((all4 6).drop 13) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 6 13 17 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P6_13
end Thomson.Radix.Fan.Pay725
