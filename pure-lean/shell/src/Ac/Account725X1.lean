import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X1B0
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H1_0_4
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000758) ++
  Ideal.unpack 337 24 (prismNat% 85000759) ++
  Ideal.unpack 338 24 (prismNat% 85000760) ++
  Ideal.unpack 338 24 (prismNat% 85000761) ++
  Ideal.unpack 337 11 0x1ab40132f9a66d590e4cbd8316e766228189486b39f6309e9501db09b8193e51cf4f85a7355c4dcc068181ab40132f9a66d590e4cbd8316e766228189486b39f6309e9501db09b8193e51cf4f85a7355c4dcc33081ab40132f9a66d590e4cbd8316e766228189486b39f6309e9501db09b8193e51cf4f85a7355c4dcc192900bde396bfd2d85eeb105a98f9866d80f5604202fa7fba3d4b400d320c3997107ea5c3b66c261e9b0c4fa361d621cd1c7678f48f2202e9f719757075517b541ce9ed5b3fe98420f464758f8d6e04c147510005d3c2361d621cd1c7678f48f2202e9f719757075517b541ce9ed5b3fe98420f464758f8d6e04c14751002df21f0aebaa636171e9016defc3006f3fcbf8ff4cf347098d45f820e246ec86d163af6e79d5fb51cf6616f708d8758873471d9e3d23c880ba7dc65d5c1d545ed5073a7b56cffa61083d191d63e35b813051d4400b5d80dcbf6f6650edd4b1d146a8f8e6a553e35c6ccdde6aee9746e47810313ca242c4df8362636cf06d859b633c5a2f9a933795efc7b4585beb847bd241f02fc97a1edf4bc811446827bcd9af150d648f54289a02b52233c5a2f9a933795efc7b4585beb847bd241f02fc97a1edf4bc811446827bcd9af150d648f54289a1554
theorem paid : balance P1_0.cost P1_2.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 1 0 4 cost :=
  Passage.glue P1_0.receipt P1_2.receipt paid
end H1_0_4
namespace M1
def cost := H1_0_4.cost
theorem receipt : Account Trace725.result 1 2 cost :=
  Account.atom H1_0_4.receipt (by decide +kernel)
end M1
end Thomson.Radix.Fan.Pay725
