import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X16B0
import Account725X16B1
import Account725X16B2
import Account725X16B3
import Account725X16B4
import Account725X16B5
import Account725X16B6
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H16_0_104
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85002956) ++
  Ideal.unpack 329 24 (prismNat% 85002957) ++
  Ideal.unpack 331 24 (prismNat% 85002958) ++
  Ideal.unpack 334 24 (prismNat% 85002959) ++
  Ideal.unpack 332 24 (prismNat% 85002960) ++
  Ideal.unpack 332 24 (prismNat% 85002961) ++
  Ideal.unpack 329 5 0x1441c7421d94161ff8f2b6fc0eb9aeae4014dc8e591c77b6a704a1505a4bc8454b526e27d477c000d06ca1581235f9c522d75be1cabf3a8aa2ca4dfea9b80da2509f8d092e03a9921564f989d292a9a00068196c23bb344c3d032d3d53d48c69761f9ea586cf0e49bde2bf30f59d630cf76380aa2c0e67ce580033f4aa93ad72dcc88d6b3f9383e8e74ce390c5aa28654424943403dfa493c6e65d70b76ee1f3b8a00039e5a2b5deba5aa1bd9b445f07f294132baffdd36940d3d53a36830e5ce679d69711b99ee24a525c001cf1
theorem paid : balance P16_0.cost P16_52.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 0 104 cost :=
  Passage.glue P16_0.receipt P16_52.receipt paid
end H16_0_104
namespace H16_104_208
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002962) ++
  Ideal.unpack 328 24 (prismNat% 85002963) ++
  Ideal.unpack 330 24 (prismNat% 85002964) ++
  Ideal.unpack 329 24 (prismNat% 85002965) ++
  Ideal.unpack 333 24 (prismNat% 85002966) ++
  Ideal.unpack 330 24 (prismNat% 85002967) ++
  Ideal.unpack 331 20 (prismNat% 85002968)
theorem paid : balance P16_104.cost P16_156.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 104 208 cost :=
  Passage.glue P16_104.receipt P16_156.receipt paid
end H16_104_208
namespace H16_0_208
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002969) ++
  Ideal.unpack 329 24 (prismNat% 85002970) ++
  Ideal.unpack 329 24 (prismNat% 85002971) ++
  Ideal.unpack 330 24 (prismNat% 85002972) ++
  Ideal.unpack 329 24 (prismNat% 85002973) ++
  Ideal.unpack 333 24 (prismNat% 85002974) ++
  Ideal.unpack 332 24 (prismNat% 85002975) ++
  Ideal.unpack 332 24 (prismNat% 85002976) ++
  Ideal.unpack 331 24 (prismNat% 85002977) ++
  Ideal.unpack 331 24 (prismNat% 85002978) ++
  Ideal.unpack 328 4 0x6ef0cdaab6dfa4faf46dc9b3e2b5c3b3fb4b140c36e7f3e40eaea1f669e07229ac70afb8628000db4ad9b54865920672b8f306ef3e4d0b4a3cf11722f450386a92e078f463c17d04902dddedc1080000db313dd980f857d0182bb32310117d1f4a88e5b2af423e1716f295de858c570a2c656db9503f523000db2027bb301f0afa0305766462022fa3e9511cb655e847c2e2de52bbd0b18ae1458cadb72a07ea4600dac
theorem paid : balance H16_0_104.cost H16_104_208.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 0 208 cost :=
  Passage.glue H16_0_104.receipt H16_104_208.receipt paid
end H16_0_208
namespace H16_208_312
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85002979) ++
  Ideal.unpack 329 24 (prismNat% 85002980) ++
  Ideal.unpack 327 24 (prismNat% 85002981) ++
  Ideal.unpack 327 24 (prismNat% 85002982) ++
  Ideal.unpack 332 24 (prismNat% 85002983) ++
  Ideal.unpack 330 24 (prismNat% 85002984) ++
  Ideal.unpack 329 24 (prismNat% 85002985) ++
  Ideal.unpack 328 2 0xbabfe8cfce5ab8b458b9802088b5ee6a7988be8273003a9ed0337b8c9c2be31ad35202a4b904000e9419e85a6ec01cd44e5cbb7bbcb4033e63c1e9d62e4de2e18b503b1e5396ab13228df015320df5000e2e
theorem paid : balance P16_208.cost P16_260.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 208 312 cost :=
  Passage.glue P16_208.receipt P16_260.receipt paid
end H16_208_312
namespace H16_364_468
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85002986) ++
  Ideal.unpack 328 24 (prismNat% 85002987) ++
  Ideal.unpack 328 24 (prismNat% 85002988) ++
  Ideal.unpack 328 24 (prismNat% 85002989) ++
  Ideal.unpack 331 24 (prismNat% 85002990) ++
  Ideal.unpack 331 24 (prismNat% 85002991) ++
  Ideal.unpack 330 24 (prismNat% 85002992)
theorem paid : balance P16_364.cost P16_416.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 364 468 cost :=
  Passage.glue P16_364.receipt P16_416.receipt paid
end H16_364_468
namespace H16_312_468
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85002993) ++
  Ideal.unpack 329 24 (prismNat% 85002994) ++
  Ideal.unpack 329 24 (prismNat% 85002995) ++
  Ideal.unpack 329 24 (prismNat% 85002996) ++
  Ideal.unpack 328 24 (prismNat% 85002997) ++
  Ideal.unpack 332 24 (prismNat% 85002998) ++
  Ideal.unpack 331 24 (prismNat% 85002999) ++
  Ideal.unpack 331 24 (prismNat% 85003000) ++
  Ideal.unpack 330 21 (prismNat% 85003001)
theorem paid : balance P16_312.cost H16_364_468.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 312 468 cost :=
  Passage.glue P16_312.receipt H16_364_468.receipt paid
end H16_312_468
namespace H16_208_468
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85003002) ++
  Ideal.unpack 328 24 (prismNat% 85003003) ++
  Ideal.unpack 329 24 (prismNat% 85003004) ++
  Ideal.unpack 328 24 (prismNat% 85003005) ++
  Ideal.unpack 329 24 (prismNat% 85003006) ++
  Ideal.unpack 328 24 (prismNat% 85003007) ++
  Ideal.unpack 328 24 (prismNat% 85003008) ++
  Ideal.unpack 330 24 (prismNat% 85003009) ++
  Ideal.unpack 331 24 (prismNat% 85003010) ++
  Ideal.unpack 331 24 (prismNat% 85003011) ++
  Ideal.unpack 330 24 (prismNat% 85003012) ++
  Ideal.unpack 330 12 0x4e75b2d8bab871a313fe38aed3571d4652c7c2d66ce21a5a96dc8666f14c4d2603dd5cd0a1e68003b7984e94fcdf3e87c090e69e35b0c5c21819d98e16831566ef236d3f5344a3279f75209ade0f4e4000edd95aa9fe52430c4ea2418c45d06daf83875e144aab342d19d26a47670315d46595cd08042bc0d8003b70d2504db0669cf4416b0b564769bb42f824b7ce35f156724585bf2c81876f4115af6803805d18000e96c4bc330391529823fa37c1d1e6abe704796496b0b5733813c08a9d029722f1699386762229ee0003a54babfe8cfce5ab8b458b9802088b5ee6a7988be8273003a9ed0337b8c9c2be31ad35202a4b904000e940eea5c4d2656d9ac1ad415c4242046efe790148cce891796272442b2b44e5d2ccd8529376215000396ce958c97b92584a6bd572bb9d076a7a80f828873e8400a8f7ba7f2cb8f9517c61313901ed5fbc000e5a7060b9244457a4bbe1068df2ac8a46e0b2f9114aaeec16a5c4c9cfb16e995d695b03993846d9000396419e85a6ec01cd44e5cbb7bbcb4033e63c1e9d62e4de2e18b503b1e5396ab13228df015320df5000e2e41ff1c13163d1000dfa48d4bba9422a6bd351178ddeb201f51051518fdb27c717319da75af8200038b58a5691aac06649faa8b541c5e63f1d9144d8a2a5248216425ac67372ddf09a08a8e30690ae8d000e2c
theorem paid : balance H16_208_312.cost H16_312_468.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 208 468 cost :=
  Passage.glue H16_208_312.receipt H16_312_468.receipt paid
end H16_208_468
namespace H16_0_468
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85003013) ++
  Ideal.unpack 330 24 (prismNat% 85003014) ++
  Ideal.unpack 329 24 (prismNat% 85003015) ++
  Ideal.unpack 329 24 (prismNat% 85003016) ++
  Ideal.unpack 330 24 (prismNat% 85003017) ++
  Ideal.unpack 329 24 (prismNat% 85003018) ++
  Ideal.unpack 329 24 (prismNat% 85003019) ++
  Ideal.unpack 333 24 (prismNat% 85003020) ++
  Ideal.unpack 332 24 (prismNat% 85003021) ++
  Ideal.unpack 332 24 (prismNat% 85003022) ++
  Ideal.unpack 332 24 (prismNat% 85003023) ++
  Ideal.unpack 331 24 (prismNat% 85003024) ++
  Ideal.unpack 332 24 (prismNat% 85003025) ++
  Ideal.unpack 330 24 (prismNat% 85003026)
theorem paid : balance H16_0_208.cost H16_208_468.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 0 468 cost :=
  Passage.glue H16_0_208.receipt H16_208_468.receipt paid
end H16_0_468
namespace H16_468_572
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85003027) ++
  Ideal.unpack 327 24 (prismNat% 85003028) ++
  Ideal.unpack 331 24 (prismNat% 85003029) ++
  Ideal.unpack 329 8 0x408b6838940b241c4ea2faaf3e93705e7249718b83fa7c2b6be2a50bab7f4ff0b027a4f4a15ac00793a94efb057d77c530d62adde0cbe37b1db9c89a96baddc01bca2aa711b5703329667fc5bb488c0003c0309d29f9be7d0f8121cd3c6b618b843033b31c2d062acdde46da7ea689464f3eea4135bc1e9c8001dbad2504db0669cf4416b0b564769bb42f824b7ce35f156724585bf2c81876f4115af6803805d18000e9614a77d82bebbe2986b156ef065f1bd8edce44d4b5d6ee00de5155388dab81994b33fe2dda446000734937210ca4c320633a71ee4f7c09e34e014ae0b4535aab8bf4f8a990f6a1c1fb2c41a157e72a5000396906e4611c80443151c5ce2bd9442a13b62de5c1c36dac0ed6e72ef7a1e94b115b1b420460745e001c58658737298a2cfed3c0be33d77851f548edb00dd38a521614cfe121385744d3da95363f187b1c000dea
theorem paid : balance P16_468.cost P16_520.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 468 572 cost :=
  Passage.glue P16_468.receipt P16_520.receipt paid
end H16_468_572
namespace H16_624_728
def cost : Vec := []
theorem paid : balance P16_624.cost P16_676.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 624 728 cost :=
  Passage.glue P16_624.receipt P16_676.receipt paid
end H16_624_728
namespace H16_572_728
def cost : Vec := []
theorem paid : balance P16_572.cost H16_624_728.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 572 728 cost :=
  Passage.glue P16_572.receipt H16_624_728.receipt paid
end H16_572_728
namespace H16_468_728
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85003027) ++
  Ideal.unpack 327 24 (prismNat% 85003028) ++
  Ideal.unpack 331 24 (prismNat% 85003029) ++
  Ideal.unpack 329 8 0x408b6838940b241c4ea2faaf3e93705e7249718b83fa7c2b6be2a50bab7f4ff0b027a4f4a15ac00793a94efb057d77c530d62adde0cbe37b1db9c89a96baddc01bca2aa711b5703329667fc5bb488c0003c0309d29f9be7d0f8121cd3c6b618b843033b31c2d062acdde46da7ea689464f3eea4135bc1e9c8001dbad2504db0669cf4416b0b564769bb42f824b7ce35f156724585bf2c81876f4115af6803805d18000e9614a77d82bebbe2986b156ef065f1bd8edce44d4b5d6ee00de5155388dab81994b33fe2dda446000734937210ca4c320633a71ee4f7c09e34e014ae0b4535aab8bf4f8a990f6a1c1fb2c41a157e72a5000396906e4611c80443151c5ce2bd9442a13b62de5c1c36dac0ed6e72ef7a1e94b115b1b420460745e001c58658737298a2cfed3c0be33d77851f548edb00dd38a521614cfe121385744d3da95363f187b1c000dea
theorem paid : balance H16_468_572.cost H16_572_728.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 468 728 cost :=
  Passage.glue H16_468_572.receipt H16_572_728.receipt paid
end H16_468_728
namespace H16_728_832
def cost : Vec := []
theorem paid : balance P16_728.cost P16_780.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 728 832 cost :=
  Passage.glue P16_728.receipt P16_780.receipt paid
end H16_728_832
namespace H16_884_969
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85003030) ++
  Ideal.unpack 331 1 0x6a31114349cd961c3a616185d81b115f9170dd1dfd5ce996da71a96f1694963160a9a57dbe748ec1c65
theorem paid : balance P16_884.cost P16_936.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 884 969 cost :=
  Passage.glue P16_884.receipt P16_936.receipt paid
end H16_884_969
namespace H16_832_969
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85003030) ++
  Ideal.unpack 331 1 0x6a31114349cd961c3a616185d81b115f9170dd1dfd5ce996da71a96f1694963160a9a57dbe748ec1c65
theorem paid : balance P16_832.cost H16_884_969.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 832 969 cost :=
  Passage.glue P16_832.receipt H16_884_969.receipt paid
end H16_832_969
namespace H16_728_969
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85003030) ++
  Ideal.unpack 331 1 0x6a31114349cd961c3a616185d81b115f9170dd1dfd5ce996da71a96f1694963160a9a57dbe748ec1c65
theorem paid : balance H16_728_832.cost H16_832_969.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 728 969 cost :=
  Passage.glue H16_728_832.receipt H16_832_969.receipt paid
end H16_728_969
namespace H16_468_969
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85003031) ++
  Ideal.unpack 330 24 (prismNat% 85003032) ++
  Ideal.unpack 333 24 (prismNat% 85003033) ++
  Ideal.unpack 329 15 (prismNat% 85003034)
theorem paid : balance H16_468_728.cost H16_728_969.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 468 969 cost :=
  Passage.glue H16_468_728.receipt H16_728_969.receipt paid
end H16_468_969
namespace H16_0_969
def cost : Vec := Ideal.unpack 329 24 (prismNat% 85003035) ++
  Ideal.unpack 329 24 (prismNat% 85003036) ++
  Ideal.unpack 329 24 (prismNat% 85003037) ++
  Ideal.unpack 329 24 (prismNat% 85003038) ++
  Ideal.unpack 329 24 (prismNat% 85003039) ++
  Ideal.unpack 329 24 (prismNat% 85003040) ++
  Ideal.unpack 329 24 (prismNat% 85003041) ++
  Ideal.unpack 332 24 (prismNat% 85003042) ++
  Ideal.unpack 331 24 (prismNat% 85003043) ++
  Ideal.unpack 331 24 (prismNat% 85003044) ++
  Ideal.unpack 331 24 (prismNat% 85003045) ++
  Ideal.unpack 331 24 (prismNat% 85003046) ++
  Ideal.unpack 332 24 (prismNat% 85003047) ++
  Ideal.unpack 330 24 (prismNat% 85003048) ++
  Ideal.unpack 330 4 0x2045b41c4a05920e27517d579f49b82f3924b8c5c1fd3e15b5f15285d5bfa7f85813d27a50ad6003c9ca53bec15f5df14c358ab77832f8dec76e7226a5aeb77006f28aa9c46d5c0cca599ff16ed2230000f004e75b2d8bab871a313fe38aed3571d4652c7c2d66ce21a5a96dc8666f14c4d2603dd5cd0a1e68003b7b09d29f9be7d0f8121cd3c6b618b843033b31c2d062acdde46da7ea689464f3eea4135bc1e9c8000edd
theorem paid : balance H16_0_468.cost H16_468_969.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 0 969 cost :=
  Passage.glue H16_0_468.receipt H16_468_969.receipt paid
end H16_0_969
namespace M16
def cost := H16_0_969.cost
theorem receipt : Account Trace725.result 16 17 cost :=
  Account.atom H16_0_969.receipt (by decide +kernel)
end M16
end Thomson.Radix.Fan.Pay725
