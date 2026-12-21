import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X14B0
import Account725X14B1
import Account725X14B2
import Account725X14B3
import Account725X14B4
import Account725X14B5
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H14_50_153
def cost : Vec := Ideal.unpack 332 24 (prismNat% 85002749) ++
  Ideal.unpack 332 24 (prismNat% 85002750) ++
  Ideal.unpack 333 24 (prismNat% 85002751) ++
  Ideal.unpack 333 24 (prismNat% 85002752) ++
  Ideal.unpack 334 24 (prismNat% 85002753) ++
  Ideal.unpack 335 24 (prismNat% 85002754) ++
  Ideal.unpack 336 24 (prismNat% 85002755) ++
  Ideal.unpack 334 24 (prismNat% 85002756) ++
  Ideal.unpack 335 24 (prismNat% 85002757) ++
  Ideal.unpack 337 24 (prismNat% 85002758) ++
  Ideal.unpack 336 24 (prismNat% 85002759) ++
  Ideal.unpack 335 24 (prismNat% 85002760) ++
  Ideal.unpack 335 24 (prismNat% 85002761) ++
  Ideal.unpack 336 24 (prismNat% 85002762) ++
  Ideal.unpack 335 17 (prismNat% 85002763)
theorem paid : balance P14_50.cost P14_101.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 50 153 cost :=
  Passage.glue P14_50.receipt P14_101.receipt paid
end H14_50_153
namespace H14_0_153
def cost : Vec := Ideal.unpack 332 24 (prismNat% 85002764) ++
  Ideal.unpack 332 24 (prismNat% 85002765) ++
  Ideal.unpack 333 24 (prismNat% 85002766) ++
  Ideal.unpack 333 24 (prismNat% 85002767) ++
  Ideal.unpack 334 24 (prismNat% 85002768) ++
  Ideal.unpack 335 24 (prismNat% 85002769) ++
  Ideal.unpack 335 24 (prismNat% 85002770) ++
  Ideal.unpack 336 24 (prismNat% 85002771) ++
  Ideal.unpack 334 24 (prismNat% 85002772) ++
  Ideal.unpack 335 24 (prismNat% 85002773) ++
  Ideal.unpack 336 24 (prismNat% 85002774) ++
  Ideal.unpack 337 24 (prismNat% 85002775) ++
  Ideal.unpack 336 24 (prismNat% 85002776) ++
  Ideal.unpack 335 24 (prismNat% 85002777) ++
  Ideal.unpack 335 24 (prismNat% 85002778) ++
  Ideal.unpack 336 24 (prismNat% 85002779) ++
  Ideal.unpack 336 24 (prismNat% 85002780) ++
  Ideal.unpack 335 14 (prismNat% 85002781)
theorem paid : balance P14_0.cost H14_50_153.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 0 153 cost :=
  Passage.glue P14_0.receipt H14_50_153.receipt paid
end H14_0_153
namespace H14_153_256
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85002782) ++
  Ideal.unpack 331 24 (prismNat% 85002783) ++
  Ideal.unpack 331 24 (prismNat% 85002784) ++
  Ideal.unpack 332 24 (prismNat% 85002785) ++
  Ideal.unpack 333 24 (prismNat% 85002786) ++
  Ideal.unpack 334 24 (prismNat% 85002787) ++
  Ideal.unpack 335 24 (prismNat% 85002788) ++
  Ideal.unpack 333 24 (prismNat% 85002789) ++
  Ideal.unpack 335 24 (prismNat% 85002790) ++
  Ideal.unpack 336 24 (prismNat% 85002791) ++
  Ideal.unpack 335 24 (prismNat% 85002792) ++
  Ideal.unpack 335 24 (prismNat% 85002793) ++
  Ideal.unpack 335 24 (prismNat% 85002794) ++
  Ideal.unpack 336 24 (prismNat% 85002795) ++
  Ideal.unpack 335 24 (prismNat% 85002796)
theorem paid : balance P14_153.cost P14_204.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 153 256 cost :=
  Passage.glue P14_153.receipt P14_204.receipt paid
end H14_153_256
namespace H14_256_355
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85002797) ++
  Ideal.unpack 331 24 (prismNat% 85002798) ++
  Ideal.unpack 332 24 (prismNat% 85002799) ++
  Ideal.unpack 333 24 (prismNat% 85002800) ++
  Ideal.unpack 333 24 (prismNat% 85002801) ++
  Ideal.unpack 334 24 (prismNat% 85002802) ++
  Ideal.unpack 332 24 (prismNat% 85002803) ++
  Ideal.unpack 334 24 (prismNat% 85002804) ++
  Ideal.unpack 334 24 (prismNat% 85002805) ++
  Ideal.unpack 335 24 (prismNat% 85002806) ++
  Ideal.unpack 335 24 (prismNat% 85002807) ++
  Ideal.unpack 335 10 0x1f451ce640518699402536fac264e3e00d476499cb29fc8d47a8121f3da1198dc70ae89b9df50200079c5179e755784a70407f75a64b6f74cd3fbf3206e672848e450dc9deb688b373a3aed7d99ed7f378000f23481a7ea01a55cb9825258abe81e95aa553d0bdbbf9493467db084667d09e2f40f9c0ec87d34378001e445a0eb9a15d13c1158589e605630e15668ca4a6d9a545b8a1204a71a1a7409b83d6d7bca174ff10003c142ca9ff7e2248941643ecdf6836d4b20c04fc773083672095f556ffcfa61a5f95e3305211eb75600077e61c57c0029f2ed1a328d2df41f58f64c7f08d514896bddec76f23e74a40a8ac46b696b8b698a90000efb7499ca4a4ecfe1986bf9a103d662b589e1d9dc1bc870e5b5ed38165b1908485a82268101c2bf30001df446d34e069ba7e51ea4714fe7c5575b0aea263c25f17b9db2dc6f346b1cae1ed4a735e7850e67e0003b328d2f15e6d70c36166098d9a6c9e2dd6337ce333b9da585fb2c72aa9309cfb6a87c7edbc097af8000765b8574cca0f9efda2e744783ae131610a8bfadbf8f90113b508d53e2efea6898b93c148e9766b20000eca
theorem paid : balance P14_256.cost P14_308.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 256 355 cost :=
  Passage.glue P14_256.receipt P14_308.receipt paid
end H14_256_355
namespace H14_153_355
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85002808) ++
  Ideal.unpack 331 24 (prismNat% 85002809) ++
  Ideal.unpack 331 24 (prismNat% 85002810) ++
  Ideal.unpack 332 24 (prismNat% 85002811) ++
  Ideal.unpack 333 24 (prismNat% 85002812) ++
  Ideal.unpack 334 24 (prismNat% 85002813) ++
  Ideal.unpack 335 24 (prismNat% 85002814) ++
  Ideal.unpack 334 24 (prismNat% 85002815) ++
  Ideal.unpack 334 24 (prismNat% 85002816) ++
  Ideal.unpack 335 24 (prismNat% 85002817) ++
  Ideal.unpack 336 24 (prismNat% 85002818) ++
  Ideal.unpack 335 24 (prismNat% 85002819) ++
  Ideal.unpack 335 24 (prismNat% 85002820) ++
  Ideal.unpack 335 24 (prismNat% 85002821) ++
  Ideal.unpack 335 24 (prismNat% 85002822) ++
  Ideal.unpack 335 24 (prismNat% 85002823) ++
  Ideal.unpack 336 24 (prismNat% 85002824) ++
  Ideal.unpack 335 24 (prismNat% 85002825) ++
  Ideal.unpack 336 14 (prismNat% 85002826)
theorem paid : balance H14_153_256.cost H14_256_355.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 153 355 cost :=
  Passage.glue H14_153_256.receipt H14_256_355.receipt paid
end H14_153_355
namespace H14_0_355
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85002827) ++
  Ideal.unpack 332 24 (prismNat% 85002828) ++
  Ideal.unpack 333 24 (prismNat% 85002829) ++
  Ideal.unpack 333 24 (prismNat% 85002830) ++
  Ideal.unpack 334 24 (prismNat% 85002831) ++
  Ideal.unpack 334 24 (prismNat% 85002832) ++
  Ideal.unpack 335 24 (prismNat% 85002833) ++
  Ideal.unpack 336 24 (prismNat% 85002834) ++
  Ideal.unpack 335 24 (prismNat% 85002835) ++
  Ideal.unpack 334 24 (prismNat% 85002836) ++
  Ideal.unpack 334 24 (prismNat% 85002837) ++
  Ideal.unpack 335 24 (prismNat% 85002838) ++
  Ideal.unpack 336 24 (prismNat% 85002839) ++
  Ideal.unpack 337 24 (prismNat% 85002840) ++
  Ideal.unpack 336 24 (prismNat% 85002841) ++
  Ideal.unpack 335 24 (prismNat% 85002842) ++
  Ideal.unpack 335 24 (prismNat% 85002843) ++
  Ideal.unpack 335 24 (prismNat% 85002844) ++
  Ideal.unpack 335 24 (prismNat% 85002845) ++
  Ideal.unpack 335 24 (prismNat% 85002846) ++
  Ideal.unpack 336 24 (prismNat% 85002847) ++
  Ideal.unpack 336 24 (prismNat% 85002848) ++
  Ideal.unpack 336 24 (prismNat% 85002849) ++
  Ideal.unpack 336 20 (prismNat% 85002850)
theorem paid : balance H14_0_153.cost H14_153_355.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 0 355 cost :=
  Passage.glue H14_0_153.receipt H14_153_355.receipt paid
end H14_0_355
namespace H14_407_511
def cost : Vec := Ideal.unpack 328 24 (prismNat% 85002851) ++
  Ideal.unpack 331 24 (prismNat% 85002852) ++
  Ideal.unpack 326 19 (prismNat% 85002853)
theorem paid : balance P14_407.cost P14_459.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 407 511 cost :=
  Passage.glue P14_407.receipt P14_459.receipt paid
end H14_407_511
namespace H14_355_511
def cost : Vec := Ideal.unpack 331 24 (prismNat% 85002854) ++
  Ideal.unpack 327 24 (prismNat% 85002855) ++
  Ideal.unpack 327 24 (prismNat% 85002856) ++
  Ideal.unpack 333 24 (prismNat% 85002857) ++
  Ideal.unpack 327 24 (prismNat% 85002858) ++
  Ideal.unpack 328 24 (prismNat% 85002859) ++
  Ideal.unpack 329 22 (prismNat% 85002860)
theorem paid : balance P14_355.cost H14_407_511.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 355 511 cost :=
  Passage.glue P14_355.receipt H14_407_511.receipt paid
end H14_355_511
namespace H14_511_615
def cost : Vec := []
theorem paid : balance P14_511.cost P14_563.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 511 615 cost :=
  Passage.glue P14_511.receipt P14_563.receipt paid
end H14_511_615
namespace H14_615_680
def cost : Vec := Ideal.unpack 334 24 (prismNat% 85002861) ++
  Ideal.unpack 334 7 0x5c6b120ea1f6d263938e23f8462bcee0dbfe77bb2021ac094ae54028a2c6aee59ee98a669c3800198422a53213fb0325002bdef743927fc5c40b5c972628f992ad2e76459082bb642be43662ad3b9560c024adfd033310c6ab9496f6718c64bc3441f19c1a057ab8fdf83e9ca5f3fb5834c006c756af0489fb9e008ef5245849f4fa77ccff121dcb9f689920e22137f656c04349d653f11c1b28f1206a471d52613c59c80232c97d804a02c3127621551eedca7166f93b353094a3c92d05e79af038abab7b1327261999e361356008b59c7e1570852c4ad5782b38e679309880a542ce3f587c34b4162c562925fdaa515da1e4ad3dd70cc022a8cd2e82f825c454fcf4e7311663cbfe2c8f54390e3c39482f9a713e91de26b7a00633cd99c06ead018a4
theorem paid : balance P14_615.cost P14_667.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 615 680 cost :=
  Passage.glue P14_615.receipt P14_667.receipt paid
end H14_615_680
namespace H14_511_680
def cost : Vec := Ideal.unpack 334 24 (prismNat% 85002861) ++
  Ideal.unpack 334 7 0x5c6b120ea1f6d263938e23f8462bcee0dbfe77bb2021ac094ae54028a2c6aee59ee98a669c3800198422a53213fb0325002bdef743927fc5c40b5c972628f992ad2e76459082bb642be43662ad3b9560c024adfd033310c6ab9496f6718c64bc3441f19c1a057ab8fdf83e9ca5f3fb5834c006c756af0489fb9e008ef5245849f4fa77ccff121dcb9f689920e22137f656c04349d653f11c1b28f1206a471d52613c59c80232c97d804a02c3127621551eedca7166f93b353094a3c92d05e79af038abab7b1327261999e361356008b59c7e1570852c4ad5782b38e679309880a542ce3f587c34b4162c562925fdaa515da1e4ad3dd70cc022a8cd2e82f825c454fcf4e7311663cbfe2c8f54390e3c39482f9a713e91de26b7a00633cd99c06ead018a4
theorem paid : balance H14_511_615.cost H14_615_680.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 511 680 cost :=
  Passage.glue H14_511_615.receipt H14_615_680.receipt paid
end H14_511_680
namespace H14_355_680
def cost : Vec := Ideal.unpack 332 24 (prismNat% 85002862) ++
  Ideal.unpack 332 24 (prismNat% 85002863) ++
  Ideal.unpack 332 24 (prismNat% 85002864) ++
  Ideal.unpack 334 24 (prismNat% 85002865) ++
  Ideal.unpack 329 24 (prismNat% 85002866) ++
  Ideal.unpack 334 24 (prismNat% 85002867) ++
  Ideal.unpack 328 24 (prismNat% 85002868) ++
  Ideal.unpack 329 8 0xa01a2d90a57873b47b9fd1d0b0190999dd967df4b40a2bc91cf61f5845c830ea617f883b7aa900073501a239ef30b579580bb5e02e89a236f48242d77d45c168efc436c1a03f67eb99e6df57981dfc8003678773022225545654e428038050684d47a827aeb5fbd774ded0fc838a1b207f99efcd848967208001b380773022225545654e428038050684d47a827aeb5fbd774ded0fc838a1b207f99efcd84896720800c6700d11cf7985abcac05daf01744d11b7a41216bbea2e0b477e21b60d01fb3f5ccf36fabcc0efe4006328005cf06e0ad2fe8557ef8726c9407dfd7247be1bd69cc1fc647df2239c4ffb7788a368cc7871002e048540d72a7bf5f7f86048371736ddcf36995dd1a4293eefd583e46d83729339aed707861a13500036bc5e176a04686dec75cdcf4ba68b3f947e538c3688b1190a535fd87100437fd32f72d0cb198592001b59
theorem paid : balance H14_355_511.cost H14_511_680.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 355 680 cost :=
  Passage.glue H14_355_511.receipt H14_511_680.receipt paid
end H14_355_680
namespace H14_0_680
def cost : Vec := Ideal.unpack 333 24 (prismNat% 85002869) ++
  Ideal.unpack 332 24 (prismNat% 85002870) ++
  Ideal.unpack 333 24 (prismNat% 85002871) ++
  Ideal.unpack 333 24 (prismNat% 85002872) ++
  Ideal.unpack 334 24 (prismNat% 85002873) ++
  Ideal.unpack 333 24 (prismNat% 85002874) ++
  Ideal.unpack 335 24 (prismNat% 85002875) ++
  Ideal.unpack 336 24 (prismNat% 85002876) ++
  Ideal.unpack 335 24 (prismNat% 85002877) ++
  Ideal.unpack 334 24 (prismNat% 85002878) ++
  Ideal.unpack 334 24 (prismNat% 85002879) ++
  Ideal.unpack 335 24 (prismNat% 85002880) ++
  Ideal.unpack 336 24 (prismNat% 85002881) ++
  Ideal.unpack 337 24 (prismNat% 85002882) ++
  Ideal.unpack 336 24 (prismNat% 85002883) ++
  Ideal.unpack 335 24 (prismNat% 85002884) ++
  Ideal.unpack 335 24 (prismNat% 85002885) ++
  Ideal.unpack 335 24 (prismNat% 85002886) ++
  Ideal.unpack 335 24 (prismNat% 85002887) ++
  Ideal.unpack 335 24 (prismNat% 85002846) ++
  Ideal.unpack 336 24 (prismNat% 85002888) ++
  Ideal.unpack 336 24 (prismNat% 85002848) ++
  Ideal.unpack 336 24 (prismNat% 85002889) ++
  Ideal.unpack 336 20 (prismNat% 85002890)
theorem paid : balance H14_0_355.cost H14_355_680.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 14 0 680 cost :=
  Passage.glue H14_0_355.receipt H14_355_680.receipt paid
end H14_0_680
namespace M14
def cost := H14_0_680.cost
theorem receipt : Account Trace725.result 14 15 cost :=
  Account.atom H14_0_680.receipt (by decide +kernel)
end M14
end Thomson.Radix.Fan.Pay725
