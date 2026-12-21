import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X0
import Account725X1
import Account725X2
import Account725X3
import Account725X4
import Account725X5
import Account725X6
import Account725X7
import Account725X8
import Account725X9
import Account725X10
import Account725X11
import Account725X12
import Account725X13
import Account725X14
import Account725X15
import Account725X16
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace HT_0_2
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000000) ++
  Ideal.unpack 337 24 (prismNat% 85000001) ++
  Ideal.unpack 336 24 (prismNat% 85000002) ++
  Ideal.unpack 338 24 (prismNat% 85000003) ++
  Ideal.unpack 338 24 (prismNat% 85000004) ++
  Ideal.unpack 337 24 (prismNat% 85000005) ++
  Ideal.unpack 332 1 0xc7b2c4e72434078e762e18114c16f7cef4fff399e9a23fd7ebb410da7c584a9e7fb01aeb74148901ceb
theorem paid : balance M0.cost M1.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 0 2 cost :=
  Account.glue M0.receipt M1.receipt paid
end HT_0_2
namespace HT_2_4
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000006) ++
  Ideal.unpack 337 24 (prismNat% 85000007) ++
  Ideal.unpack 337 24 (prismNat% 85000008) ++
  Ideal.unpack 338 24 (prismNat% 85000009) ++
  Ideal.unpack 337 24 (prismNat% 85000010) ++
  Ideal.unpack 337 24 (prismNat% 85000011) ++
  Ideal.unpack 338 24 (prismNat% 85000012) ++
  Ideal.unpack 337 24 (prismNat% 85000013) ++
  Ideal.unpack 339 24 (prismNat% 85000014) ++
  Ideal.unpack 338 24 (prismNat% 85000015) ++
  Ideal.unpack 338 24 (prismNat% 85000016) ++
  Ideal.unpack 339 24 (prismNat% 85000017) ++
  Ideal.unpack 338 24 (prismNat% 85000018) ++
  Ideal.unpack 339 24 (prismNat% 85000019) ++
  Ideal.unpack 336 20 (prismNat% 85000020)
theorem paid : balance M2.cost M3.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 2 4 cost :=
  Account.glue M2.receipt M3.receipt paid
end HT_2_4
namespace HT_0_4
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000021) ++
  Ideal.unpack 336 24 (prismNat% 85000022) ++
  Ideal.unpack 337 24 (prismNat% 85000023) ++
  Ideal.unpack 338 24 (prismNat% 85000024) ++
  Ideal.unpack 338 24 (prismNat% 85000025) ++
  Ideal.unpack 337 24 (prismNat% 85000026) ++
  Ideal.unpack 337 24 (prismNat% 85000027) ++
  Ideal.unpack 338 24 (prismNat% 85000028) ++
  Ideal.unpack 338 24 (prismNat% 85000029) ++
  Ideal.unpack 337 24 (prismNat% 85000030) ++
  Ideal.unpack 339 24 (prismNat% 85000031) ++
  Ideal.unpack 338 24 (prismNat% 85000032) ++
  Ideal.unpack 338 24 (prismNat% 85000033) ++
  Ideal.unpack 339 24 (prismNat% 85000034) ++
  Ideal.unpack 338 24 (prismNat% 85000035) ++
  Ideal.unpack 338 24 (prismNat% 85000036) ++
  Ideal.unpack 339 24 (prismNat% 85000037) ++
  Ideal.unpack 336 8 0x721aa7f17bc95f5bf4f528c808284b92d7646f3114cee00e8b70d8832d76283b260be86c1877ddc01d9ee3ef76dd93c440992857c6dd1dbab627aa2caa9a741f08cf5b7ed7a9e74e4e853b9bc9a7bc254b001d9d38b5a2caa6fb38326a00342e7f04d8bf2a2666930f596c67b33b2f79c665f71aa77765200676a2701d9a0716b45954df67064d400685cfe09b17e544ccd261eb2d8cf66765ef38ccbee354eeeca400ced44e1cef0c7b2c4e72434078e762e18114c16f7cef4fff399e9a23fd7ebb410da7c584a9e7fb01aeb74148901ceb38fbddb764f110264a15f1b7476ead89ea8b2aa69d07c233d6dfb5ea79d393a14ee6f269ef0952c01c6722c440239813f81370eebaf28c6acaa32d811b691480ca026239d6a79f404c63bd807af261be9bb81c650e2d68b2a9bece0c9a800d0b9fc1362fca8999a4c3d65b19eccecbde71997dc6a9ddd948019da89c1c0b
theorem paid : balance HT_0_2.cost HT_2_4.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 0 4 cost :=
  Account.glue HT_0_2.receipt HT_2_4.receipt paid
end HT_0_4
namespace HT_4_6
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000038) ++
  Ideal.unpack 337 24 (prismNat% 85000039) ++
  Ideal.unpack 338 24 (prismNat% 85000040) ++
  Ideal.unpack 339 24 (prismNat% 85000041) ++
  Ideal.unpack 338 24 (prismNat% 85000042) ++
  Ideal.unpack 339 24 (prismNat% 85000043) ++
  Ideal.unpack 338 24 (prismNat% 85000044) ++
  Ideal.unpack 339 24 (prismNat% 85000045) ++
  Ideal.unpack 340 24 (prismNat% 85000046) ++
  Ideal.unpack 339 24 (prismNat% 85000047) ++
  Ideal.unpack 338 24 (prismNat% 85000048) ++
  Ideal.unpack 339 24 (prismNat% 85000049) ++
  Ideal.unpack 339 24 (prismNat% 85000050) ++
  Ideal.unpack 338 24 (prismNat% 85000051) ++
  Ideal.unpack 338 24 (prismNat% 85000052) ++
  Ideal.unpack 340 24 (prismNat% 85000053) ++
  Ideal.unpack 339 24 (prismNat% 85000054) ++
  Ideal.unpack 339 24 (prismNat% 85000055) ++
  Ideal.unpack 339 24 (prismNat% 85000056) ++
  Ideal.unpack 340 24 (prismNat% 85000057) ++
  Ideal.unpack 340 24 (prismNat% 85000058) ++
  Ideal.unpack 340 24 (prismNat% 85000059) ++
  Ideal.unpack 340 24 (prismNat% 85000060) ++
  Ideal.unpack 341 24 (prismNat% 85000061) ++
  Ideal.unpack 339 24 (prismNat% 85000062) ++
  Ideal.unpack 339 22 (prismNat% 85000063)
theorem paid : balance M4.cost M5.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 4 6 cost :=
  Account.glue M4.receipt M5.receipt paid
end HT_4_6
namespace HT_6_8
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000064) ++
  Ideal.unpack 337 24 (prismNat% 85000065) ++
  Ideal.unpack 337 24 (prismNat% 85000066) ++
  Ideal.unpack 339 24 (prismNat% 85000067) ++
  Ideal.unpack 339 24 (prismNat% 85000068) ++
  Ideal.unpack 339 24 (prismNat% 85000069) ++
  Ideal.unpack 338 24 (prismNat% 85000070) ++
  Ideal.unpack 340 24 (prismNat% 85000071) ++
  Ideal.unpack 341 24 (prismNat% 85000072) ++
  Ideal.unpack 340 24 (prismNat% 85000073) ++
  Ideal.unpack 338 24 (prismNat% 85000074) ++
  Ideal.unpack 340 24 (prismNat% 85000075) ++
  Ideal.unpack 341 24 (prismNat% 85000076) ++
  Ideal.unpack 341 24 (prismNat% 85000077) ++
  Ideal.unpack 339 24 (prismNat% 85000078) ++
  Ideal.unpack 338 24 (prismNat% 85000079) ++
  Ideal.unpack 341 24 (prismNat% 85000080) ++
  Ideal.unpack 342 24 (prismNat% 85000081) ++
  Ideal.unpack 341 24 (prismNat% 85000082) ++
  Ideal.unpack 338 24 (prismNat% 85000083) ++
  Ideal.unpack 339 24 (prismNat% 85000084) ++
  Ideal.unpack 339 24 (prismNat% 85000085) ++
  Ideal.unpack 342 24 (prismNat% 85000086) ++
  Ideal.unpack 342 24 (prismNat% 85000087) ++
  Ideal.unpack 339 24 (prismNat% 85000088) ++
  Ideal.unpack 339 24 (prismNat% 85000089) ++
  Ideal.unpack 341 24 (prismNat% 85000090) ++
  Ideal.unpack 341 24 (prismNat% 85000091) ++
  Ideal.unpack 342 24 (prismNat% 85000092) ++
  Ideal.unpack 339 24 (prismNat% 85000093) ++
  Ideal.unpack 342 24 (prismNat% 85000094) ++
  Ideal.unpack 341 24 (prismNat% 85000095) ++
  Ideal.unpack 341 24 (prismNat% 85000096) ++
  Ideal.unpack 340 24 (prismNat% 85000097) ++
  Ideal.unpack 341 24 (prismNat% 85000098) ++
  Ideal.unpack 339 24 (prismNat% 85000099) ++
  Ideal.unpack 340 2 0x84b054bbfefdac4f3a9bff8e82490855ae73df00febe0557dd85a2d8689a6fbb4f72e1661982e2a001f05a3d21155693b2efb40a9bc99ffa1ad6f3186ef9e550fbc71ce60e9a65ec17d62d6c3aaff404df80001f04
theorem paid : balance M6.cost M7.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 6 8 cost :=
  Account.glue M6.receipt M7.receipt paid
end HT_6_8
namespace HT_4_8
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000100) ++
  Ideal.unpack 338 24 (prismNat% 85000101) ++
  Ideal.unpack 338 24 (prismNat% 85000102) ++
  Ideal.unpack 337 24 (prismNat% 85000103) ++
  Ideal.unpack 339 24 (prismNat% 85000104) ++
  Ideal.unpack 339 24 (prismNat% 85000105) ++
  Ideal.unpack 340 24 (prismNat% 85000106) ++
  Ideal.unpack 340 24 (prismNat% 85000107) ++
  Ideal.unpack 338 24 (prismNat% 85000108) ++
  Ideal.unpack 340 24 (prismNat% 85000109) ++
  Ideal.unpack 341 24 (prismNat% 85000110) ++
  Ideal.unpack 341 24 (prismNat% 85000111) ++
  Ideal.unpack 338 24 (prismNat% 85000112) ++
  Ideal.unpack 339 24 (prismNat% 85000113) ++
  Ideal.unpack 340 24 (prismNat% 85000114) ++
  Ideal.unpack 340 24 (prismNat% 85000115) ++
  Ideal.unpack 341 24 (prismNat% 85000116) ++
  Ideal.unpack 338 24 (prismNat% 85000117) ++
  Ideal.unpack 338 24 (prismNat% 85000118) ++
  Ideal.unpack 338 24 (prismNat% 85000119) ++
  Ideal.unpack 339 24 (prismNat% 85000120) ++
  Ideal.unpack 341 24 (prismNat% 85000121) ++
  Ideal.unpack 342 24 (prismNat% 85000122) ++
  Ideal.unpack 341 24 (prismNat% 85000123) ++
  Ideal.unpack 337 24 (prismNat% 85000124) ++
  Ideal.unpack 339 24 (prismNat% 85000125) ++
  Ideal.unpack 339 24 (prismNat% 85000126) ++
  Ideal.unpack 339 24 (prismNat% 85000127) ++
  Ideal.unpack 340 24 (prismNat% 85000128) ++
  Ideal.unpack 342 24 (prismNat% 85000129) ++
  Ideal.unpack 341 24 (prismNat% 85000130) ++
  Ideal.unpack 342 24 (prismNat% 85000131) ++
  Ideal.unpack 340 24 (prismNat% 85000132) ++
  Ideal.unpack 339 24 (prismNat% 85000133) ++
  Ideal.unpack 341 24 (prismNat% 85000134) ++
  Ideal.unpack 340 24 (prismNat% 85000135) ++
  Ideal.unpack 341 24 (prismNat% 85000136) ++
  Ideal.unpack 342 24 (prismNat% 85000137) ++
  Ideal.unpack 338 24 (prismNat% 85000138) ++
  Ideal.unpack 340 24 (prismNat% 85000139) ++
  Ideal.unpack 342 24 (prismNat% 85000140) ++
  Ideal.unpack 341 24 (prismNat% 85000141) ++
  Ideal.unpack 341 24 (prismNat% 85000142) ++
  Ideal.unpack 339 24 (prismNat% 85000143) ++
  Ideal.unpack 340 24 (prismNat% 85000144) ++
  Ideal.unpack 341 24 (prismNat% 85000145) ++
  Ideal.unpack 339 24 (prismNat% 85000146) ++
  Ideal.unpack 340 23 (prismNat% 85000147)
theorem paid : balance HT_4_6.cost HT_6_8.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 4 8 cost :=
  Account.glue HT_4_6.receipt HT_6_8.receipt paid
end HT_4_8
namespace HT_0_8
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000148) ++
  Ideal.unpack 337 24 (prismNat% 85000149) ++
  Ideal.unpack 338 24 (prismNat% 85000150) ++
  Ideal.unpack 337 24 (prismNat% 85000151) ++
  Ideal.unpack 339 24 (prismNat% 85000152) ++
  Ideal.unpack 339 24 (prismNat% 85000153) ++
  Ideal.unpack 339 24 (prismNat% 85000154) ++
  Ideal.unpack 340 24 (prismNat% 85000155) ++
  Ideal.unpack 340 24 (prismNat% 85000156) ++
  Ideal.unpack 338 24 (prismNat% 85000157) ++
  Ideal.unpack 340 24 (prismNat% 85000158) ++
  Ideal.unpack 341 24 (prismNat% 85000159) ++
  Ideal.unpack 341 24 (prismNat% 85000160) ++
  Ideal.unpack 338 24 (prismNat% 85000161) ++
  Ideal.unpack 338 24 (prismNat% 85000162) ++
  Ideal.unpack 339 24 (prismNat% 85000163) ++
  Ideal.unpack 339 24 (prismNat% 85000164) ++
  Ideal.unpack 340 24 (prismNat% 85000165) ++
  Ideal.unpack 341 24 (prismNat% 85000166) ++
  Ideal.unpack 341 24 (prismNat% 85000167) ++
  Ideal.unpack 338 24 (prismNat% 85000168) ++
  Ideal.unpack 338 24 (prismNat% 85000169) ++
  Ideal.unpack 338 24 (prismNat% 85000170) ++
  Ideal.unpack 338 24 (prismNat% 85000171) ++
  Ideal.unpack 341 24 (prismNat% 85000172) ++
  Ideal.unpack 340 24 (prismNat% 85000173) ++
  Ideal.unpack 342 24 (prismNat% 85000174) ++
  Ideal.unpack 340 24 (prismNat% 85000175) ++
  Ideal.unpack 337 24 (prismNat% 85000176) ++
  Ideal.unpack 339 24 (prismNat% 85000177) ++
  Ideal.unpack 339 24 (prismNat% 85000178) ++
  Ideal.unpack 339 24 (prismNat% 85000179) ++
  Ideal.unpack 339 24 (prismNat% 85000180) ++
  Ideal.unpack 341 24 (prismNat% 85000181) ++
  Ideal.unpack 342 24 (prismNat% 85000182) ++
  Ideal.unpack 342 24 (prismNat% 85000183) ++
  Ideal.unpack 338 24 (prismNat% 85000184) ++
  Ideal.unpack 340 24 (prismNat% 85000185) ++
  Ideal.unpack 339 24 (prismNat% 85000186) ++
  Ideal.unpack 340 24 (prismNat% 85000187) ++
  Ideal.unpack 341 24 (prismNat% 85000188) ++
  Ideal.unpack 341 24 (prismNat% 85000189) ++
  Ideal.unpack 342 24 (prismNat% 85000190) ++
  Ideal.unpack 340 24 (prismNat% 85000191) ++
  Ideal.unpack 339 24 (prismNat% 85000192) ++
  Ideal.unpack 340 24 (prismNat% 85000193) ++
  Ideal.unpack 342 24 (prismNat% 85000194) ++
  Ideal.unpack 341 24 (prismNat% 85000195) ++
  Ideal.unpack 341 24 (prismNat% 85000196) ++
  Ideal.unpack 341 24 (prismNat% 85000197) ++
  Ideal.unpack 339 24 (prismNat% 85000198) ++
  Ideal.unpack 340 24 (prismNat% 85000199) ++
  Ideal.unpack 341 24 (prismNat% 85000200) ++
  Ideal.unpack 336 24 (prismNat% 85000201) ++
  Ideal.unpack 340 19 (prismNat% 85000202)
theorem paid : balance HT_0_4.cost HT_4_8.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 0 8 cost :=
  Account.glue HT_0_4.receipt HT_4_8.receipt paid
end HT_0_8
namespace HT_8_10
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000203) ++
  Ideal.unpack 337 24 (prismNat% 85000204) ++
  Ideal.unpack 337 24 (prismNat% 85000205) ++
  Ideal.unpack 337 24 (prismNat% 85000206) ++
  Ideal.unpack 338 24 (prismNat% 85000207) ++
  Ideal.unpack 339 24 (prismNat% 85000208) ++
  Ideal.unpack 338 24 (prismNat% 85000209) ++
  Ideal.unpack 339 24 (prismNat% 85000210) ++
  Ideal.unpack 339 24 (prismNat% 85000211) ++
  Ideal.unpack 340 24 (prismNat% 85000212) ++
  Ideal.unpack 340 24 (prismNat% 85000213) ++
  Ideal.unpack 338 24 (prismNat% 85000214) ++
  Ideal.unpack 339 24 (prismNat% 85000215) ++
  Ideal.unpack 339 24 (prismNat% 85000216) ++
  Ideal.unpack 341 24 (prismNat% 85000217) ++
  Ideal.unpack 342 24 (prismNat% 85000218) ++
  Ideal.unpack 342 24 (prismNat% 85000219) ++
  Ideal.unpack 342 24 (prismNat% 85000220) ++
  Ideal.unpack 338 24 (prismNat% 85000221) ++
  Ideal.unpack 338 24 (prismNat% 85000222) ++
  Ideal.unpack 340 24 (prismNat% 85000223) ++
  Ideal.unpack 342 24 (prismNat% 85000224) ++
  Ideal.unpack 341 24 (prismNat% 85000225) ++
  Ideal.unpack 342 24 (prismNat% 85000226) ++
  Ideal.unpack 343 24 (prismNat% 85000227) ++
  Ideal.unpack 343 24 (prismNat% 85000228) ++
  Ideal.unpack 338 24 (prismNat% 85000229) ++
  Ideal.unpack 339 24 (prismNat% 85000230) ++
  Ideal.unpack 340 24 (prismNat% 85000231) ++
  Ideal.unpack 340 24 (prismNat% 85000232) ++
  Ideal.unpack 342 24 (prismNat% 85000233) ++
  Ideal.unpack 343 24 (prismNat% 85000234) ++
  Ideal.unpack 344 24 (prismNat% 85000235) ++
  Ideal.unpack 337 24 (prismNat% 85000236) ++
  Ideal.unpack 339 24 (prismNat% 85000237) ++
  Ideal.unpack 339 24 (prismNat% 85000238) ++
  Ideal.unpack 341 24 (prismNat% 85000239) ++
  Ideal.unpack 342 24 (prismNat% 85000240) ++
  Ideal.unpack 343 24 (prismNat% 85000241) ++
  Ideal.unpack 337 24 (prismNat% 85000242) ++
  Ideal.unpack 340 24 (prismNat% 85000243) ++
  Ideal.unpack 341 24 (prismNat% 85000244) ++
  Ideal.unpack 343 24 (prismNat% 85000245) ++
  Ideal.unpack 336 24 (prismNat% 85000246) ++
  Ideal.unpack 341 24 (prismNat% 85000247) ++
  Ideal.unpack 340 1 0xa408869a62ae0cfd0ba9897659b9d2f73111ef4df63b8586ac588795a9b10470c830deccc3e55ae000f39
theorem paid : balance M8.cost M9.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 8 10 cost :=
  Account.glue M8.receipt M9.receipt paid
end HT_8_10
namespace HT_10_12
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000248) ++
  Ideal.unpack 336 24 (prismNat% 85000249) ++
  Ideal.unpack 337 24 (prismNat% 85000250) ++
  Ideal.unpack 337 24 (prismNat% 85000251) ++
  Ideal.unpack 337 24 (prismNat% 85000252) ++
  Ideal.unpack 337 24 (prismNat% 85000253) ++
  Ideal.unpack 338 24 (prismNat% 85000254) ++
  Ideal.unpack 338 24 (prismNat% 85000255) ++
  Ideal.unpack 338 24 (prismNat% 85000256) ++
  Ideal.unpack 338 24 (prismNat% 85000257) ++
  Ideal.unpack 337 24 (prismNat% 85000258) ++
  Ideal.unpack 338 24 (prismNat% 85000259) ++
  Ideal.unpack 337 24 (prismNat% 85000260) ++
  Ideal.unpack 338 24 (prismNat% 85000261) ++
  Ideal.unpack 339 24 (prismNat% 85000262) ++
  Ideal.unpack 339 24 (prismNat% 85000263) ++
  Ideal.unpack 339 24 (prismNat% 85000264) ++
  Ideal.unpack 340 24 (prismNat% 85000265) ++
  Ideal.unpack 340 24 (prismNat% 85000266) ++
  Ideal.unpack 338 24 (prismNat% 85000267) ++
  Ideal.unpack 337 24 (prismNat% 85000268) ++
  Ideal.unpack 338 24 (prismNat% 85000269) ++
  Ideal.unpack 338 24 (prismNat% 85000270) ++
  Ideal.unpack 338 24 (prismNat% 85000271) ++
  Ideal.unpack 337 24 (prismNat% 85000272) ++
  Ideal.unpack 339 24 (prismNat% 85000273) ++
  Ideal.unpack 340 24 (prismNat% 85000274) ++
  Ideal.unpack 338 24 (prismNat% 85000275) ++
  Ideal.unpack 341 24 (prismNat% 85000276) ++
  Ideal.unpack 341 24 (prismNat% 85000277) ++
  Ideal.unpack 337 24 (prismNat% 85000278) ++
  Ideal.unpack 337 24 (prismNat% 85000279) ++
  Ideal.unpack 339 24 (prismNat% 85000280) ++
  Ideal.unpack 338 24 (prismNat% 85000281) ++
  Ideal.unpack 339 24 (prismNat% 85000282) ++
  Ideal.unpack 340 24 (prismNat% 85000283) ++
  Ideal.unpack 340 24 (prismNat% 85000284) ++
  Ideal.unpack 342 24 (prismNat% 85000285) ++
  Ideal.unpack 342 24 (prismNat% 85000286) ++
  Ideal.unpack 337 24 (prismNat% 85000287) ++
  Ideal.unpack 338 24 (prismNat% 85000288) ++
  Ideal.unpack 338 24 (prismNat% 85000289) ++
  Ideal.unpack 340 24 (prismNat% 85000290) ++
  Ideal.unpack 340 24 (prismNat% 85000291) ++
  Ideal.unpack 341 24 (prismNat% 85000292) ++
  Ideal.unpack 341 24 (prismNat% 85000293) ++
  Ideal.unpack 338 24 (prismNat% 85000294) ++
  Ideal.unpack 340 24 (prismNat% 85000295) ++
  Ideal.unpack 340 4 0x677ecd34869b38c67f7e639829ffea43eba656f81ccd0939bb319fb7950f7a94f50a0a1022b1f0c000f3c857fb06c7a04cf9ac9b9d1f82661ee549161b350300918a40b42f9d703ea4cea200db2cafb1ae90000f3b29b0d2131fa374badb1617386d9f0bac64195f744ef2f5e9593f17facb46f0a56af5ae7c55059c0000f3a19dfb34d21a6ce319fdf98e60a7ffa90fae995be0733424e6ecc67ede543dea53d42828408ac7c3000f38
theorem paid : balance M10.cost M11.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 10 12 cost :=
  Account.glue M10.receipt M11.receipt paid
end HT_10_12
namespace HT_8_12
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000296) ++
  Ideal.unpack 337 24 (prismNat% 85000297) ++
  Ideal.unpack 337 24 (prismNat% 85000298) ++
  Ideal.unpack 338 24 (prismNat% 85000299) ++
  Ideal.unpack 338 24 (prismNat% 85000300) ++
  Ideal.unpack 339 24 (prismNat% 85000301) ++
  Ideal.unpack 338 24 (prismNat% 85000302) ++
  Ideal.unpack 338 24 (prismNat% 85000303) ++
  Ideal.unpack 339 24 (prismNat% 85000304) ++
  Ideal.unpack 339 24 (prismNat% 85000305) ++
  Ideal.unpack 340 24 (prismNat% 85000306) ++
  Ideal.unpack 340 24 (prismNat% 85000307) ++
  Ideal.unpack 338 24 (prismNat% 85000308) ++
  Ideal.unpack 338 24 (prismNat% 85000309) ++
  Ideal.unpack 339 24 (prismNat% 85000310) ++
  Ideal.unpack 339 24 (prismNat% 85000311) ++
  Ideal.unpack 340 24 (prismNat% 85000312) ++
  Ideal.unpack 341 24 (prismNat% 85000313) ++
  Ideal.unpack 342 24 (prismNat% 85000314) ++
  Ideal.unpack 342 24 (prismNat% 85000315) ++
  Ideal.unpack 342 24 (prismNat% 85000316) ++
  Ideal.unpack 342 24 (prismNat% 85000317) ++
  Ideal.unpack 338 24 (prismNat% 85000318) ++
  Ideal.unpack 338 24 (prismNat% 85000319) ++
  Ideal.unpack 338 24 (prismNat% 85000320) ++
  Ideal.unpack 340 24 (prismNat% 85000321) ++
  Ideal.unpack 339 24 (prismNat% 85000322) ++
  Ideal.unpack 341 24 (prismNat% 85000323) ++
  Ideal.unpack 342 24 (prismNat% 85000324) ++
  Ideal.unpack 340 24 (prismNat% 85000325) ++
  Ideal.unpack 342 24 (prismNat% 85000326) ++
  Ideal.unpack 343 24 (prismNat% 85000327) ++
  Ideal.unpack 343 24 (prismNat% 85000328) ++
  Ideal.unpack 343 24 (prismNat% 85000329) ++
  Ideal.unpack 338 24 (prismNat% 85000330) ++
  Ideal.unpack 338 24 (prismNat% 85000331) ++
  Ideal.unpack 338 24 (prismNat% 85000332) ++
  Ideal.unpack 338 24 (prismNat% 85000333) ++
  Ideal.unpack 339 24 (prismNat% 85000334) ++
  Ideal.unpack 340 24 (prismNat% 85000335) ++
  Ideal.unpack 340 24 (prismNat% 85000336) ++
  Ideal.unpack 339 24 (prismNat% 85000337) ++
  Ideal.unpack 341 24 (prismNat% 85000338) ++
  Ideal.unpack 342 24 (prismNat% 85000339) ++
  Ideal.unpack 339 24 (prismNat% 85000340) ++
  Ideal.unpack 343 24 (prismNat% 85000341) ++
  Ideal.unpack 343 24 (prismNat% 85000342) ++
  Ideal.unpack 344 24 (prismNat% 85000343) ++
  Ideal.unpack 338 24 (prismNat% 85000344) ++
  Ideal.unpack 337 24 (prismNat% 85000345) ++
  Ideal.unpack 338 24 (prismNat% 85000346) ++
  Ideal.unpack 339 24 (prismNat% 85000347) ++
  Ideal.unpack 338 24 (prismNat% 85000348) ++
  Ideal.unpack 339 24 (prismNat% 85000349) ++
  Ideal.unpack 339 24 (prismNat% 85000350) ++
  Ideal.unpack 340 24 (prismNat% 85000351) ++
  Ideal.unpack 341 24 (prismNat% 85000352) ++
  Ideal.unpack 340 24 (prismNat% 85000353) ++
  Ideal.unpack 341 24 (prismNat% 85000354) ++
  Ideal.unpack 343 24 (prismNat% 85000355) ++
  Ideal.unpack 343 24 (prismNat% 85000356) ++
  Ideal.unpack 337 24 (prismNat% 85000357) ++
  Ideal.unpack 338 24 (prismNat% 85000358) ++
  Ideal.unpack 338 24 (prismNat% 85000359) ++
  Ideal.unpack 340 24 (prismNat% 85000360) ++
  Ideal.unpack 340 24 (prismNat% 85000361) ++
  Ideal.unpack 340 24 (prismNat% 85000362) ++
  Ideal.unpack 340 24 (prismNat% 85000363) ++
  Ideal.unpack 342 24 (prismNat% 85000364) ++
  Ideal.unpack 343 24 (prismNat% 85000365) ++
  Ideal.unpack 336 24 (prismNat% 85000366) ++
  Ideal.unpack 338 24 (prismNat% 85000367) ++
  Ideal.unpack 340 24 (prismNat% 85000368) ++
  Ideal.unpack 341 18 (prismNat% 85000369)
theorem paid : balance HT_8_10.cost HT_10_12.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 8 12 cost :=
  Account.glue HT_8_10.receipt HT_10_12.receipt paid
end HT_8_12
namespace HT_12_14
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000370) ++
  Ideal.unpack 335 24 (prismNat% 85000371) ++
  Ideal.unpack 335 24 (prismNat% 85000372) ++
  Ideal.unpack 336 24 (prismNat% 85000373) ++
  Ideal.unpack 337 24 (prismNat% 85000374) ++
  Ideal.unpack 336 24 (prismNat% 85000375) ++
  Ideal.unpack 337 24 (prismNat% 85000376) ++
  Ideal.unpack 336 24 (prismNat% 85000377) ++
  Ideal.unpack 336 24 (prismNat% 85000378) ++
  Ideal.unpack 336 24 (prismNat% 85000379) ++
  Ideal.unpack 336 24 (prismNat% 85000380) ++
  Ideal.unpack 337 24 (prismNat% 85000381) ++
  Ideal.unpack 337 24 (prismNat% 85000382) ++
  Ideal.unpack 338 24 (prismNat% 85000383) ++
  Ideal.unpack 339 24 (prismNat% 85000384) ++
  Ideal.unpack 339 24 (prismNat% 85000385) ++
  Ideal.unpack 337 24 (prismNat% 85000386) ++
  Ideal.unpack 337 24 (prismNat% 85000387) ++
  Ideal.unpack 337 24 (prismNat% 85000388) ++
  Ideal.unpack 337 24 (prismNat% 85000389) ++
  Ideal.unpack 337 24 (prismNat% 85000390) ++
  Ideal.unpack 337 24 (prismNat% 85000391) ++
  Ideal.unpack 338 24 (prismNat% 85000392) ++
  Ideal.unpack 338 24 (prismNat% 85000393) ++
  Ideal.unpack 339 24 (prismNat% 85000394) ++
  Ideal.unpack 338 24 (prismNat% 85000395) ++
  Ideal.unpack 340 24 (prismNat% 85000396) ++
  Ideal.unpack 339 24 (prismNat% 85000397) ++
  Ideal.unpack 340 24 (prismNat% 85000398) ++
  Ideal.unpack 336 24 (prismNat% 85000399) ++
  Ideal.unpack 337 24 (prismNat% 85000400) ++
  Ideal.unpack 338 24 (prismNat% 85000401) ++
  Ideal.unpack 338 24 (prismNat% 85000402) ++
  Ideal.unpack 338 24 (prismNat% 85000403) ++
  Ideal.unpack 338 24 (prismNat% 85000404) ++
  Ideal.unpack 339 24 (prismNat% 85000405) ++
  Ideal.unpack 340 24 (prismNat% 85000406) ++
  Ideal.unpack 340 24 (prismNat% 85000407) ++
  Ideal.unpack 338 24 (prismNat% 85000408) ++
  Ideal.unpack 337 24 (prismNat% 85000409) ++
  Ideal.unpack 338 24 (prismNat% 85000410) ++
  Ideal.unpack 339 24 (prismNat% 85000411) ++
  Ideal.unpack 339 5 0x120d4a09b354aad4e3e6e7e83489f56a2611a849a5080bd28e8f0baeab09a7fc2b6041f4b8b5360000f3c289de695d37e805f00c789ca7636682ed5a7baa5b3521a99c0c1da4900d5b9f7619894669f97b98001e725ca294dc10ef7e14eeb7725ca6470b149620041a163ce3270c1664e07dbf33a66f7712094e6b2de003cd26b1e4fc47a94224573cc447545caded73d3a3fca614c363fcf3b4a5e07887c30630e1ea4da7d08000799cabfcae07e481aac7594cdb25a37c325fd32ed671fa93abb75ae8593fb8ca0602d2b8d9ec2357fb000f32
theorem paid : balance M12.cost M13.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 12 14 cost :=
  Account.glue M12.receipt M13.receipt paid
end HT_12_14
namespace HT_15_17
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85000412) ++
  Ideal.unpack 330 24 (prismNat% 85000413) ++
  Ideal.unpack 330 24 (prismNat% 85000414) ++
  Ideal.unpack 329 24 (prismNat% 85000415) ++
  Ideal.unpack 330 24 (prismNat% 85000416) ++
  Ideal.unpack 331 24 (prismNat% 85000417) ++
  Ideal.unpack 333 24 (prismNat% 85000418) ++
  Ideal.unpack 331 24 (prismNat% 85000419) ++
  Ideal.unpack 331 24 (prismNat% 85000420) ++
  Ideal.unpack 331 24 (prismNat% 85000421) ++
  Ideal.unpack 330 24 (prismNat% 85000422) ++
  Ideal.unpack 330 24 (prismNat% 85000423) ++
  Ideal.unpack 332 24 (prismNat% 85000424) ++
  Ideal.unpack 331 24 (prismNat% 85000425) ++
  Ideal.unpack 331 24 (prismNat% 85000426) ++
  Ideal.unpack 331 24 (prismNat% 85000427) ++
  Ideal.unpack 332 24 (prismNat% 85000428) ++
  Ideal.unpack 329 24 (prismNat% 85000429) ++
  Ideal.unpack 330 20 (prismNat% 85000430)
theorem paid : balance M15.cost M16.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 15 17 cost :=
  Account.glue M15.receipt M16.receipt paid
end HT_15_17
namespace HT_14_17
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85000431) ++
  Ideal.unpack 332 24 (prismNat% 85000432) ++
  Ideal.unpack 333 24 (prismNat% 85000433) ++
  Ideal.unpack 333 24 (prismNat% 85000434) ++
  Ideal.unpack 334 24 (prismNat% 85000435) ++
  Ideal.unpack 333 24 (prismNat% 85000436) ++
  Ideal.unpack 335 24 (prismNat% 85000437) ++
  Ideal.unpack 336 24 (prismNat% 85000438) ++
  Ideal.unpack 335 24 (prismNat% 85000439) ++
  Ideal.unpack 334 24 (prismNat% 85000440) ++
  Ideal.unpack 334 24 (prismNat% 85000441) ++
  Ideal.unpack 334 24 (prismNat% 85000442) ++
  Ideal.unpack 335 24 (prismNat% 85000443) ++
  Ideal.unpack 336 24 (prismNat% 85000444) ++
  Ideal.unpack 336 24 (prismNat% 85000445) ++
  Ideal.unpack 337 24 (prismNat% 85000446) ++
  Ideal.unpack 334 24 (prismNat% 85000447) ++
  Ideal.unpack 336 24 (prismNat% 85000448) ++
  Ideal.unpack 335 24 (prismNat% 85000449) ++
  Ideal.unpack 335 24 (prismNat% 85000450) ++
  Ideal.unpack 335 24 (prismNat% 85000451) ++
  Ideal.unpack 335 24 (prismNat% 85000452) ++
  Ideal.unpack 335 24 (prismNat% 85000453) ++
  Ideal.unpack 333 24 (prismNat% 85000454) ++
  Ideal.unpack 335 24 (prismNat% 85000455) ++
  Ideal.unpack 335 24 (prismNat% 85000456) ++
  Ideal.unpack 336 24 (prismNat% 85000457) ++
  Ideal.unpack 335 24 (prismNat% 85000458) ++
  Ideal.unpack 336 24 (prismNat% 85000459) ++
  Ideal.unpack 336 24 (prismNat% 85000460) ++
  Ideal.unpack 336 24 (prismNat% 85000461) ++
  Ideal.unpack 336 24 (prismNat% 85000462) ++
  Ideal.unpack 336 24 (prismNat% 85000463) ++
  Ideal.unpack 335 13 (prismNat% 85000464)
theorem paid : balance M14.cost HT_15_17.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 14 17 cost :=
  Account.glue M14.receipt HT_15_17.receipt paid
end HT_14_17
namespace HT_12_17
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000465) ++
  Ideal.unpack 335 24 (prismNat% 85000466) ++
  Ideal.unpack 335 24 (prismNat% 85000467) ++
  Ideal.unpack 336 24 (prismNat% 85000468) ++
  Ideal.unpack 337 24 (prismNat% 85000469) ++
  Ideal.unpack 336 24 (prismNat% 85000470) ++
  Ideal.unpack 337 24 (prismNat% 85000471) ++
  Ideal.unpack 336 24 (prismNat% 85000472) ++
  Ideal.unpack 336 24 (prismNat% 85000473) ++
  Ideal.unpack 336 24 (prismNat% 85000474) ++
  Ideal.unpack 336 24 (prismNat% 85000475) ++
  Ideal.unpack 337 24 (prismNat% 85000476) ++
  Ideal.unpack 337 24 (prismNat% 85000382) ++
  Ideal.unpack 338 24 (prismNat% 85000477) ++
  Ideal.unpack 339 24 (prismNat% 85000384) ++
  Ideal.unpack 339 24 (prismNat% 85000478) ++
  Ideal.unpack 337 24 (prismNat% 85000479) ++
  Ideal.unpack 336 24 (prismNat% 85000480) ++
  Ideal.unpack 337 24 (prismNat% 85000481) ++
  Ideal.unpack 337 24 (prismNat% 85000482) ++
  Ideal.unpack 337 24 (prismNat% 85000483) ++
  Ideal.unpack 337 24 (prismNat% 85000484) ++
  Ideal.unpack 337 24 (prismNat% 85000485) ++
  Ideal.unpack 337 24 (prismNat% 85000486) ++
  Ideal.unpack 338 24 (prismNat% 85000487) ++
  Ideal.unpack 337 24 (prismNat% 85000488) ++
  Ideal.unpack 338 24 (prismNat% 85000489) ++
  Ideal.unpack 339 24 (prismNat% 85000490) ++
  Ideal.unpack 338 24 (prismNat% 85000491) ++
  Ideal.unpack 340 24 (prismNat% 85000492) ++
  Ideal.unpack 339 24 (prismNat% 85000493) ++
  Ideal.unpack 340 24 (prismNat% 85000494) ++
  Ideal.unpack 335 24 (prismNat% 85000495) ++
  Ideal.unpack 335 24 (prismNat% 85000496) ++
  Ideal.unpack 337 24 (prismNat% 85000497) ++
  Ideal.unpack 335 24 (prismNat% 85000498) ++
  Ideal.unpack 337 24 (prismNat% 85000499) ++
  Ideal.unpack 335 24 (prismNat% 85000500) ++
  Ideal.unpack 337 24 (prismNat% 85000501) ++
  Ideal.unpack 338 24 (prismNat% 85000502) ++
  Ideal.unpack 337 24 (prismNat% 85000503) ++
  Ideal.unpack 337 24 (prismNat% 85000504) ++
  Ideal.unpack 338 24 (prismNat% 85000505) ++
  Ideal.unpack 338 24 (prismNat% 85000506) ++
  Ideal.unpack 338 24 (prismNat% 85000507) ++
  Ideal.unpack 337 24 (prismNat% 85000508) ++
  Ideal.unpack 338 24 (prismNat% 85000509) ++
  Ideal.unpack 339 24 (prismNat% 85000510) ++
  Ideal.unpack 338 24 (prismNat% 85000511) ++
  Ideal.unpack 340 24 (prismNat% 85000512) ++
  Ideal.unpack 340 24 (prismNat% 85000513) ++
  Ideal.unpack 340 24 (prismNat% 85000514) ++
  Ideal.unpack 335 24 (prismNat% 85000515) ++
  Ideal.unpack 335 24 (prismNat% 85000516) ++
  Ideal.unpack 335 24 (prismNat% 85000517) ++
  Ideal.unpack 337 24 (prismNat% 85000518) ++
  Ideal.unpack 335 24 (prismNat% 85000519) ++
  Ideal.unpack 337 24 (prismNat% 85000520) ++
  Ideal.unpack 334 24 (prismNat% 85000521) ++
  Ideal.unpack 337 24 (prismNat% 85000522) ++
  Ideal.unpack 337 24 (prismNat% 85000523) ++
  Ideal.unpack 337 24 (prismNat% 85000524) ++
  Ideal.unpack 338 24 (prismNat% 85000525) ++
  Ideal.unpack 339 24 (prismNat% 85000526) ++
  Ideal.unpack 339 15 (prismNat% 85000527)
theorem paid : balance HT_12_14.cost HT_14_17.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 12 17 cost :=
  Account.glue HT_12_14.receipt HT_14_17.receipt paid
end HT_12_17
namespace HT_8_17
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000528) ++
  Ideal.unpack 337 24 (prismNat% 85000529) ++
  Ideal.unpack 337 24 (prismNat% 85000530) ++
  Ideal.unpack 338 24 (prismNat% 85000531) ++
  Ideal.unpack 338 24 (prismNat% 85000532) ++
  Ideal.unpack 339 24 (prismNat% 85000533) ++
  Ideal.unpack 338 24 (prismNat% 85000534) ++
  Ideal.unpack 338 24 (prismNat% 85000535) ++
  Ideal.unpack 339 24 (prismNat% 85000536) ++
  Ideal.unpack 339 24 (prismNat% 85000537) ++
  Ideal.unpack 340 24 (prismNat% 85000306) ++
  Ideal.unpack 340 24 (prismNat% 85000307) ++
  Ideal.unpack 338 24 (prismNat% 85000538) ++
  Ideal.unpack 338 24 (prismNat% 85000539) ++
  Ideal.unpack 339 24 (prismNat% 85000540) ++
  Ideal.unpack 339 24 (prismNat% 85000541) ++
  Ideal.unpack 340 24 (prismNat% 85000542) ++
  Ideal.unpack 341 24 (prismNat% 85000543) ++
  Ideal.unpack 342 24 (prismNat% 85000314) ++
  Ideal.unpack 342 24 (prismNat% 85000315) ++
  Ideal.unpack 342 24 (prismNat% 85000316) ++
  Ideal.unpack 342 24 (prismNat% 85000544) ++
  Ideal.unpack 338 24 (prismNat% 85000545) ++
  Ideal.unpack 338 24 (prismNat% 85000546) ++
  Ideal.unpack 338 24 (prismNat% 85000547) ++
  Ideal.unpack 338 24 (prismNat% 85000548) ++
  Ideal.unpack 340 24 (prismNat% 85000549) ++
  Ideal.unpack 339 24 (prismNat% 85000550) ++
  Ideal.unpack 341 24 (prismNat% 85000551) ++
  Ideal.unpack 342 24 (prismNat% 85000552) ++
  Ideal.unpack 340 24 (prismNat% 85000553) ++
  Ideal.unpack 342 24 (prismNat% 85000554) ++
  Ideal.unpack 343 24 (prismNat% 85000555) ++
  Ideal.unpack 343 24 (prismNat% 85000556) ++
  Ideal.unpack 343 24 (prismNat% 85000557) ++
  Ideal.unpack 338 24 (prismNat% 85000558) ++
  Ideal.unpack 338 24 (prismNat% 85000559) ++
  Ideal.unpack 338 24 (prismNat% 85000560) ++
  Ideal.unpack 339 24 (prismNat% 85000561) ++
  Ideal.unpack 338 24 (prismNat% 85000562) ++
  Ideal.unpack 338 24 (prismNat% 85000563) ++
  Ideal.unpack 339 24 (prismNat% 85000564) ++
  Ideal.unpack 339 24 (prismNat% 85000565) ++
  Ideal.unpack 340 24 (prismNat% 85000566) ++
  Ideal.unpack 339 24 (prismNat% 85000567) ++
  Ideal.unpack 340 24 (prismNat% 85000568) ++
  Ideal.unpack 341 24 (prismNat% 85000569) ++
  Ideal.unpack 342 24 (prismNat% 85000570) ++
  Ideal.unpack 339 24 (prismNat% 85000571) ++
  Ideal.unpack 343 24 (prismNat% 85000572) ++
  Ideal.unpack 343 24 (prismNat% 85000573) ++
  Ideal.unpack 344 24 (prismNat% 85000574) ++
  Ideal.unpack 337 24 (prismNat% 85000575) ++
  Ideal.unpack 337 24 (prismNat% 85000576) ++
  Ideal.unpack 338 24 (prismNat% 85000577) ++
  Ideal.unpack 338 24 (prismNat% 85000578) ++
  Ideal.unpack 337 24 (prismNat% 85000579) ++
  Ideal.unpack 338 24 (prismNat% 85000580) ++
  Ideal.unpack 338 24 (prismNat% 85000581) ++
  Ideal.unpack 338 24 (prismNat% 85000582) ++
  Ideal.unpack 339 24 (prismNat% 85000583) ++
  Ideal.unpack 338 24 (prismNat% 85000584) ++
  Ideal.unpack 338 24 (prismNat% 85000585) ++
  Ideal.unpack 338 24 (prismNat% 85000586) ++
  Ideal.unpack 339 24 (prismNat% 85000587) ++
  Ideal.unpack 340 24 (prismNat% 85000588) ++
  Ideal.unpack 337 24 (prismNat% 85000589) ++
  Ideal.unpack 339 24 (prismNat% 85000590) ++
  Ideal.unpack 340 24 (prismNat% 85000591) ++
  Ideal.unpack 341 24 (prismNat% 85000592) ++
  Ideal.unpack 340 24 (prismNat% 85000593) ++
  Ideal.unpack 341 24 (prismNat% 85000594) ++
  Ideal.unpack 343 24 (prismNat% 85000595) ++
  Ideal.unpack 343 24 (prismNat% 85000596) ++
  Ideal.unpack 342 24 (prismNat% 85000597) ++
  Ideal.unpack 335 24 (prismNat% 85000598) ++
  Ideal.unpack 337 24 (prismNat% 85000599) ++
  Ideal.unpack 336 24 (prismNat% 85000600) ++
  Ideal.unpack 337 24 (prismNat% 85000601) ++
  Ideal.unpack 337 24 (prismNat% 85000602) ++
  Ideal.unpack 337 24 (prismNat% 85000603) ++
  Ideal.unpack 338 24 (prismNat% 85000604) ++
  Ideal.unpack 337 24 (prismNat% 85000605) ++
  Ideal.unpack 337 24 (prismNat% 85000606) ++
  Ideal.unpack 337 24 (prismNat% 85000607) ++
  Ideal.unpack 338 24 (prismNat% 85000608) ++
  Ideal.unpack 337 24 (prismNat% 85000609) ++
  Ideal.unpack 338 24 (prismNat% 85000610) ++
  Ideal.unpack 339 24 (prismNat% 85000611) ++
  Ideal.unpack 340 24 (prismNat% 85000612) ++
  Ideal.unpack 339 24 (prismNat% 85000613) ++
  Ideal.unpack 337 24 (prismNat% 85000614) ++
  Ideal.unpack 340 24 (prismNat% 85000615) ++
  Ideal.unpack 340 24 (prismNat% 85000616) ++
  Ideal.unpack 341 24 (prismNat% 85000617) ++
  Ideal.unpack 341 24 (prismNat% 85000618) ++
  Ideal.unpack 342 24 (prismNat% 85000619) ++
  Ideal.unpack 343 24 (prismNat% 85000620) ++
  Ideal.unpack 333 24 (prismNat% 85000621) ++
  Ideal.unpack 335 24 (prismNat% 85000622) ++
  Ideal.unpack 335 24 (prismNat% 85000623) ++
  Ideal.unpack 336 24 (prismNat% 85000624) ++
  Ideal.unpack 337 24 (prismNat% 85000625) ++
  Ideal.unpack 336 24 (prismNat% 85000626) ++
  Ideal.unpack 337 24 (prismNat% 85000627) ++
  Ideal.unpack 336 24 (prismNat% 85000628) ++
  Ideal.unpack 338 24 (prismNat% 85000629) ++
  Ideal.unpack 336 24 (prismNat% 85000630) ++
  Ideal.unpack 338 24 (prismNat% 85000631) ++
  Ideal.unpack 338 24 (prismNat% 85000632) ++
  Ideal.unpack 339 24 (prismNat% 85000633) ++
  Ideal.unpack 339 24 (prismNat% 85000634) ++
  Ideal.unpack 341 24 (prismNat% 85000635) ++
  Ideal.unpack 340 3 0x798c173e39efe39b63654b805e89dfae11b7ff41c1d5150c49c0ab6640192291206a4c04db6726c000f3c857fb06c7a04cf9ac9b9d1f82661ee549161b350300918a40b42f9d703ea4cea200db2cafb1ae90000f3b29b0d2131fa374badb1617386d9f0bac64195f744ef2f5e9593f17facb46f0a56af5ae7c55059c0000f3a
theorem paid : balance HT_8_12.cost HT_12_17.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 8 17 cost :=
  Account.glue HT_8_12.receipt HT_12_17.receipt paid
end HT_8_17
namespace HT_0_17
def cost : Vec := Ideal.unpack 334 24 (prismNat% 85000636) ++
  Ideal.unpack 336 24 (prismNat% 85000637) ++
  Ideal.unpack 338 24 (prismNat% 85000638) ++
  Ideal.unpack 336 24 (prismNat% 85000639) ++
  Ideal.unpack 339 24 (prismNat% 85000640) ++
  Ideal.unpack 338 24 (prismNat% 85000641) ++
  Ideal.unpack 339 24 (prismNat% 85000642) ++
  Ideal.unpack 340 24 (prismNat% 85000643) ++
  Ideal.unpack 340 24 (prismNat% 85000644) ++
  Ideal.unpack 339 24 (prismNat% 85000645) ++
  Ideal.unpack 340 24 (prismNat% 85000646) ++
  Ideal.unpack 341 24 (prismNat% 85000647) ++
  Ideal.unpack 341 24 (prismNat% 85000648) ++
  Ideal.unpack 338 24 (prismNat% 85000649) ++
  Ideal.unpack 338 24 (prismNat% 85000650) ++
  Ideal.unpack 340 24 (prismNat% 85000651) ++
  Ideal.unpack 340 24 (prismNat% 85000652) ++
  Ideal.unpack 340 24 (prismNat% 85000653) ++
  Ideal.unpack 341 24 (prismNat% 85000654) ++
  Ideal.unpack 341 24 (prismNat% 85000655) ++
  Ideal.unpack 337 24 (prismNat% 85000656) ++
  Ideal.unpack 339 24 (prismNat% 85000657) ++
  Ideal.unpack 339 24 (prismNat% 85000658) ++
  Ideal.unpack 340 24 (prismNat% 85000659) ++
  Ideal.unpack 341 24 (prismNat% 85000660) ++
  Ideal.unpack 340 24 (prismNat% 85000661) ++
  Ideal.unpack 342 24 (prismNat% 85000662) ++
  Ideal.unpack 342 24 (prismNat% 85000663) ++
  Ideal.unpack 343 24 (prismNat% 85000664) ++
  Ideal.unpack 337 24 (prismNat% 85000665) ++
  Ideal.unpack 338 24 (prismNat% 85000666) ++
  Ideal.unpack 338 24 (prismNat% 85000667) ++
  Ideal.unpack 338 24 (prismNat% 85000668) ++
  Ideal.unpack 340 24 (prismNat% 85000669) ++
  Ideal.unpack 339 24 (prismNat% 85000670) ++
  Ideal.unpack 339 24 (prismNat% 85000671) ++
  Ideal.unpack 341 24 (prismNat% 85000672) ++
  Ideal.unpack 342 24 (prismNat% 85000673) ++
  Ideal.unpack 341 24 (prismNat% 85000674) ++
  Ideal.unpack 343 24 (prismNat% 85000675) ++
  Ideal.unpack 343 24 (prismNat% 85000676) ++
  Ideal.unpack 344 24 (prismNat% 85000677) ++
  Ideal.unpack 338 24 (prismNat% 85000678) ++
  Ideal.unpack 337 24 (prismNat% 85000679) ++
  Ideal.unpack 338 24 (prismNat% 85000680) ++
  Ideal.unpack 338 24 (prismNat% 85000681) ++
  Ideal.unpack 338 24 (prismNat% 85000682) ++
  Ideal.unpack 337 24 (prismNat% 85000683) ++
  Ideal.unpack 338 24 (prismNat% 85000684) ++
  Ideal.unpack 339 24 (prismNat% 85000685) ++
  Ideal.unpack 340 24 (prismNat% 85000686) ++
  Ideal.unpack 338 24 (prismNat% 85000687) ++
  Ideal.unpack 339 24 (prismNat% 85000688) ++
  Ideal.unpack 341 24 (prismNat% 85000689) ++
  Ideal.unpack 342 24 (prismNat% 85000690) ++
  Ideal.unpack 341 24 (prismNat% 85000691) ++
  Ideal.unpack 341 24 (prismNat% 85000692) ++
  Ideal.unpack 343 24 (prismNat% 85000693) ++
  Ideal.unpack 344 24 (prismNat% 85000694) ++
  Ideal.unpack 343 24 (prismNat% 85000695) ++
  Ideal.unpack 337 24 (prismNat% 85000696) ++
  Ideal.unpack 338 24 (prismNat% 85000697) ++
  Ideal.unpack 337 24 (prismNat% 85000698) ++
  Ideal.unpack 337 24 (prismNat% 85000699) ++
  Ideal.unpack 337 24 (prismNat% 85000700) ++
  Ideal.unpack 337 24 (prismNat% 85000701) ++
  Ideal.unpack 338 24 (prismNat% 85000702) ++
  Ideal.unpack 339 24 (prismNat% 85000703) ++
  Ideal.unpack 338 24 (prismNat% 85000704) ++
  Ideal.unpack 338 24 (prismNat% 85000705) ++
  Ideal.unpack 338 24 (prismNat% 85000706) ++
  Ideal.unpack 339 24 (prismNat% 85000707) ++
  Ideal.unpack 340 24 (prismNat% 85000708) ++
  Ideal.unpack 340 24 (prismNat% 85000709) ++
  Ideal.unpack 339 24 (prismNat% 85000710) ++
  Ideal.unpack 339 24 (prismNat% 85000711) ++
  Ideal.unpack 341 24 (prismNat% 85000712) ++
  Ideal.unpack 342 24 (prismNat% 85000713) ++
  Ideal.unpack 342 24 (prismNat% 85000714) ++
  Ideal.unpack 341 24 (prismNat% 85000715) ++
  Ideal.unpack 343 24 (prismNat% 85000716) ++
  Ideal.unpack 343 24 (prismNat% 85000717) ++
  Ideal.unpack 335 24 (prismNat% 85000718) ++
  Ideal.unpack 335 24 (prismNat% 85000719) ++
  Ideal.unpack 337 24 (prismNat% 85000720) ++
  Ideal.unpack 336 24 (prismNat% 85000721) ++
  Ideal.unpack 337 24 (prismNat% 85000722) ++
  Ideal.unpack 336 24 (prismNat% 85000723) ++
  Ideal.unpack 337 24 (prismNat% 85000724) ++
  Ideal.unpack 338 24 (prismNat% 85000725) ++
  Ideal.unpack 337 24 (prismNat% 85000726) ++
  Ideal.unpack 337 24 (prismNat% 85000727) ++
  Ideal.unpack 337 24 (prismNat% 85000728) ++
  Ideal.unpack 338 24 (prismNat% 85000729) ++
  Ideal.unpack 338 24 (prismNat% 85000730) ++
  Ideal.unpack 338 24 (prismNat% 85000731) ++
  Ideal.unpack 339 24 (prismNat% 85000732) ++
  Ideal.unpack 340 24 (prismNat% 85000733) ++
  Ideal.unpack 339 24 (prismNat% 85000734) ++
  Ideal.unpack 337 24 (prismNat% 85000735) ++
  Ideal.unpack 340 24 (prismNat% 85000736) ++
  Ideal.unpack 340 24 (prismNat% 85000737) ++
  Ideal.unpack 341 24 (prismNat% 85000738) ++
  Ideal.unpack 341 24 (prismNat% 85000739) ++
  Ideal.unpack 342 24 (prismNat% 85000740) ++
  Ideal.unpack 343 24 (prismNat% 85000741) ++
  Ideal.unpack 333 24 (prismNat% 85000742) ++
  Ideal.unpack 335 24 (prismNat% 85000743) ++
  Ideal.unpack 335 24 (prismNat% 85000744) ++
  Ideal.unpack 335 24 (prismNat% 85000745) ++
  Ideal.unpack 337 24 (prismNat% 85000746) ++
  Ideal.unpack 335 24 (prismNat% 85000747) ++
  Ideal.unpack 337 24 (prismNat% 85000748) ++
  Ideal.unpack 336 24 (prismNat% 85000749) ++
  Ideal.unpack 338 24 (prismNat% 85000750) ++
  Ideal.unpack 337 24 (prismNat% 85000751) ++
  Ideal.unpack 338 24 (prismNat% 85000752) ++
  Ideal.unpack 338 24 (prismNat% 85000753) ++
  Ideal.unpack 339 24 (prismNat% 85000754) ++
  Ideal.unpack 339 24 (prismNat% 85000755) ++
  Ideal.unpack 340 24 (prismNat% 85000756) ++
  Ideal.unpack 341 18 (prismNat% 85000757)
theorem paid : balance HT_0_8.cost HT_8_17.cost cost = true := by decide +kernel
theorem receipt : Account Trace725.result 0 17 cost :=
  Account.glue HT_0_8.receipt HT_8_17.receipt paid
end HT_0_17
def result := HT_0_17.cost
theorem checked : Account Trace725.result 0 17 result := HT_0_17.receipt
theorem len : Trace725.result.length = 102 := by decide +kernel
def multiple : Nat := 12100

end Thomson.Radix.Fan.Pay725
