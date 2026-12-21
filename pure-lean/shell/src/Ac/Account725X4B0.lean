import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_0
def v : List UV := [
  bottle 49 (prismNat% 85063102),
  bottle 49 (prismNat% 85063103),
  bottle 49 (prismNat% 85063104)]
def w : List Nat := [
  (prismNat% 85063105),
  (prismNat% 85063106),
  (prismNat% 85063107)]
def cost : Vec := Ideal.unpack 342 25 (prismNat% 85063108) ++
  Ideal.unpack 337 25 (prismNat% 85063109) ++
  Ideal.unpack 336 25 (prismNat% 85063110) ++
  Ideal.unpack 337 25 (prismNat% 85063111) ++
  Ideal.unpack 337 25 (prismNat% 85063112) ++
  Ideal.unpack 338 25 (prismNat% 85063113) ++
  Ideal.unpack 337 25 (prismNat% 85063114) ++
  Ideal.unpack 338 25 (prismNat% 85063115) ++
  Ideal.unpack 337 25 (prismNat% 85063116) ++
  Ideal.unpack 337 24 (prismNat% 85063117)
theorem matched : tests Trace725.result 4 0 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 0 3 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_0
namespace P4_3
def v : List UV := [
  bottle 42 (prismNat% 85063118),
  bottle 35 (prismNat% 85063119),
  bottle 49 (prismNat% 85063120)]
def w : List Nat := [
  (prismNat% 85063121),
  (prismNat% 85063122),
  (prismNat% 85063123)]
def cost : Vec := Ideal.unpack 342 25 (prismNat% 85063124) ++
  Ideal.unpack 335 25 (prismNat% 85063125) ++
  Ideal.unpack 336 25 (prismNat% 85063126) ++
  Ideal.unpack 337 25 (prismNat% 85063127) ++
  Ideal.unpack 337 25 (prismNat% 85063128) ++
  Ideal.unpack 337 25 (prismNat% 85063129) ++
  Ideal.unpack 337 25 (prismNat% 85063130) ++
  Ideal.unpack 337 7 0x1d0a8581687835d52ced976f5292312f043d3b8574bfff54ff70b1d32c562090201d3f9ca17da980079481d0a8581687835d52ced976f5292312f043d3b8574bfff54ff70b1d32c562090201d3f9ca17da98039fa0e8542c0b43c1aea9676cbb7a9491897821e9dc2ba5fffaa7fb858e9962b1048100e9fce50bed4c01c0d7d6ae5ef15d1cd24d626fafb304128362db8cd0d0ca787c22633ddb2f8535c845a5cc321d244b1200547c45ad2f09c876179c0f7da172e177a92d650f9795f1cce7fc038ab5426478cf41e745e377fe328b002a203eb572f78ae8e6926b137d7d9820941b16dc66868653c3e11319eed97c29ae422d2e6190e9225890141c222d69784e43b0bce07bed0b970bbd496b287cbcaf8e673fe01c55aa1323c67a0f3a2f1bbff19458099a
theorem matched : tests Trace725.result 4 3 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 3) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 3 6 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_3
end Thomson.Radix.Fan.Pay725
