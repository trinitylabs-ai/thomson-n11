import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X3B0
import Account725X3B1
import Account725X3B2
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H3_3_9
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000796) ++
  Ideal.unpack 337 24 (prismNat% 85000797) ++
  Ideal.unpack 338 24 (prismNat% 85000798) ++
  Ideal.unpack 338 24 (prismNat% 85000799) ++
  Ideal.unpack 339 24 (prismNat% 85000800) ++
  Ideal.unpack 338 24 (prismNat% 85000801) ++
  Ideal.unpack 339 24 (prismNat% 85000802) ++
  Ideal.unpack 339 24 (prismNat% 85000803) ++
  Ideal.unpack 339 24 (prismNat% 85000804) ++
  Ideal.unpack 339 14 (prismNat% 85000805)
theorem paid : balance P3_3.cost P3_6.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 3 9 cost :=
  Passage.glue P3_3.receipt P3_6.receipt paid
end H3_3_9
namespace H3_0_9
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000806) ++
  Ideal.unpack 337 24 (prismNat% 85000807) ++
  Ideal.unpack 338 24 (prismNat% 85000808) ++
  Ideal.unpack 338 24 (prismNat% 85000809) ++
  Ideal.unpack 339 24 (prismNat% 85000810) ++
  Ideal.unpack 339 24 (prismNat% 85000811) ++
  Ideal.unpack 339 24 (prismNat% 85000812) ++
  Ideal.unpack 340 24 (prismNat% 85000813) ++
  Ideal.unpack 339 24 (prismNat% 85000814) ++
  Ideal.unpack 339 22 (prismNat% 85000815)
theorem paid : balance P3_0.cost H3_3_9.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 0 9 cost :=
  Passage.glue P3_0.receipt H3_3_9.receipt paid
end H3_0_9
namespace H3_12_20
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000816) ++
  Ideal.unpack 337 24 (prismNat% 85000817) ++
  Ideal.unpack 336 24 (prismNat% 85000818) ++
  Ideal.unpack 338 24 (prismNat% 85000819) ++
  Ideal.unpack 337 24 (prismNat% 85000820) ++
  Ideal.unpack 338 24 (prismNat% 85000821) ++
  Ideal.unpack 339 24 (prismNat% 85000822) ++
  Ideal.unpack 338 21 (prismNat% 85000823)
theorem paid : balance P3_12.cost P3_16.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 12 20 cost :=
  Passage.glue P3_12.receipt P3_16.receipt paid
end H3_12_20
namespace H3_9_20
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000824) ++
  Ideal.unpack 337 24 (prismNat% 85000825) ++
  Ideal.unpack 337 24 (prismNat% 85000826) ++
  Ideal.unpack 338 24 (prismNat% 85000827) ++
  Ideal.unpack 337 24 (prismNat% 85000828) ++
  Ideal.unpack 338 24 (prismNat% 85000829) ++
  Ideal.unpack 339 24 (prismNat% 85000830) ++
  Ideal.unpack 338 24 (prismNat% 85000831) ++
  Ideal.unpack 338 24 (prismNat% 85000832) ++
  Ideal.unpack 336 4 0x86c05a5bc45bc4e5f91d5aeec895f4b06d21e3a0661e698d9e8f0cf56fd4888b7f51225c82a8ab0017cae8fd98cb547111a782d4617e263816366d5cfafe9b9834e6a99e4a9cc989aab982f0bfadf4045a8017c7f1135170b9562481280dfa198383c7f4db605022895b17fa6cad5cf6c6b03feae06f7b142bf6d58017c21e226a2e172ac4902501bf43307078fe9b6c0a04512b62ff4d95ab9ed8d607fd5c0def62857edab01700
theorem paid : balance P3_9.cost H3_12_20.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 9 20 cost :=
  Passage.glue P3_9.receipt H3_12_20.receipt paid
end H3_9_20
namespace H3_0_20
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000833) ++
  Ideal.unpack 337 24 (prismNat% 85000834) ++
  Ideal.unpack 338 24 (prismNat% 85000835) ++
  Ideal.unpack 337 24 (prismNat% 85000836) ++
  Ideal.unpack 338 24 (prismNat% 85000837) ++
  Ideal.unpack 339 24 (prismNat% 85000838) ++
  Ideal.unpack 338 24 (prismNat% 85000839) ++
  Ideal.unpack 339 24 (prismNat% 85000840) ++
  Ideal.unpack 339 24 (prismNat% 85000841) ++
  Ideal.unpack 339 22 (prismNat% 85000842)
theorem paid : balance H3_0_9.cost H3_9_20.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 0 20 cost :=
  Passage.glue H3_0_9.receipt H3_9_20.receipt paid
end H3_0_20
namespace M3
def cost := H3_0_20.cost
theorem receipt : Account Trace725.result 3 4 cost :=
  Account.atom H3_0_20.receipt (by decide +kernel)
end M3
end Thomson.Radix.Fan.Pay725
