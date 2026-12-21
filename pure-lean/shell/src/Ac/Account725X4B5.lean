import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_31
def v : List UV := [
  bottle 35 (prismNat% 85063248),
  bottle 35 (prismNat% 85063249),
  bottle 30 (prismNat% 85063250),
  bottle 25 (prismNat% 85063251)]
def w : List Nat := [
  (prismNat% 85063252),
  (prismNat% 85063253),
  (prismNat% 85063254),
  (prismNat% 85063255)]
def cost : Vec := Ideal.unpack 342 25 (prismNat% 85063256) ++
  Ideal.unpack 335 25 (prismNat% 85063257) ++
  Ideal.unpack 336 25 (prismNat% 85063258) ++
  Ideal.unpack 334 25 (prismNat% 85063259) ++
  Ideal.unpack 334 25 (prismNat% 85063260) ++
  Ideal.unpack 334 25 (prismNat% 85063261) ++
  Ideal.unpack 333 10 0x39e0296c006cff90e8a76542ac61a8f37888849705049bfec57c50b35c82cc8a9dca2dc46d3ba8000f8716909f33bccd3bf0ada479828b5cfe76b6b534da8c2fc0ef737a588e44a0e624ec3494bad1bec0007b0116909f33bccd3bf0ada479828b5cfe76b6b534da8c2fc0ef737a588e44a0e624ec3494bad1bec003b11cf014b600367fc87453b2a15630d479bc44424b82824dff62be2859ae4166454ee516e2369dd4001d5045a427ccef334efc2b691e60a2d73f9dadad4d36a30bf03bdcde9623912839893b0d252eb46fb000df279e42cb361107fccbcdf8bab214503aaeacbdc157f88e4576e4c92f3f855a5eefc06de708afd300060e414eb78bd0e891c7c01047300b4342d6e9b29cf06b07dd546956168079d5bd87c43c8a2c3d499000afd8414eb78bd0e891c7c01047300b4342d6e9b29cf06b07dd546956168079d5bd87c43c8a2c3d4990056c5f3bed193626652bf54f9100d8f35e8660e9fe3c054a157fa0ed5f4c55f0ac93e3d9485eb5685e002b3d324d6563906838e58f6e14c6e91f07c877097e0b7387a1fe9140c70ccbeb8fbcdcb21e9afe31800158c
theorem matched : tests Trace725.result 4 31 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 31) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 31 35 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_31
end Thomson.Radix.Fan.Pay725
