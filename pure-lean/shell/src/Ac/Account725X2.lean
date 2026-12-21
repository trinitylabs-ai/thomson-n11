import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X2B0
import Account725X2B1
import Account725X2B2
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H2_0_4
def cost : Vec := Ideal.unpack 336 24 (prismNat% 85000762) ++
  Ideal.unpack 336 24 (prismNat% 85000763) ++
  Ideal.unpack 337 24 (prismNat% 85000764) ++
  Ideal.unpack 338 24 (prismNat% 85000765) ++
  Ideal.unpack 337 24 (prismNat% 85000766) ++
  Ideal.unpack 338 24 (prismNat% 85000767) ++
  Ideal.unpack 338 24 (prismNat% 85000768) ++
  Ideal.unpack 338 24 (prismNat% 85000769) ++
  Ideal.unpack 336 7 0xe3ef76dd93c440992857c6dd1dbab627aa2caa9a741f08cf5b7ed7a9e74e4e853b9bc9a7bc254b001d9d38b5a2caa6fb38326a00342e7f04d8bf2a2666930f596c67b33b2f79c665f71aa77765200676a2701d9a0716b45954df67064d400685cfe09b17e544ccd261eb2d8cf66765ef38ccbee354eeeca400ced44e1cef38fbddb764f110264a15f1b7476ead89ea8b2aa69d07c233d6dfb5ea79d393a14ee6f269ef0952c01c670e2d68b2a9bece0c9a800d0b9fc1362fca8999a4c3d65b19eccecbde71997dc6a9ddd948019da89c1c0b00c9a242d08a99ab5deaab64338abbe635eb3333d1fdafba544460a8cd6c1535b41a8c1238fa895e1b815f304e9e464daf1aff99f1069b5ae233b506cbcd87ae674895115aafdfe301f6045d9764547f33400a04
theorem paid : balance P2_0.cost P2_2.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 0 4 cost :=
  Passage.glue P2_0.receipt P2_2.receipt paid
end H2_0_4
namespace H2_6_10
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000770) ++
  Ideal.unpack 335 24 (prismNat% 85000771) ++
  Ideal.unpack 335 24 (prismNat% 85000772) ++
  Ideal.unpack 336 24 (prismNat% 85000773) ++
  Ideal.unpack 336 24 (prismNat% 85000774) ++
  Ideal.unpack 336 24 (prismNat% 85000775) ++
  Ideal.unpack 336 24 (prismNat% 85000776) ++
  Ideal.unpack 336 12 0x85f243ebc3b2b45902d51f2fda7caf0425f64a363b8b1e83cc0678af475c9033930109fc665503001a042800fb777a5967437e9b03fada1378036455cd35d48c457928f722a38e9b615179fe6df17c9db4001a0005001f6eef4b2ce86fd3607f5b426f006c8ab9a6ba9188af251ee45471d36c2a2f3fcdbe2f93b680198a217c90faf0ecad1640b547cbf69f2bc1097d928d8ee2c7a0f3019e2bd1d7240ce4c0427f199540c0198405001f6eef4b2ce86fd3607f5b426f006c8ab9a6ba9188af251ee45471d36c2a2f3fcdbe2f93b680192905001f6eef4b2ce86fd3607f5b426f006c8ab9a6ba9188af251ee45471d36c2a2f3fcdbe2f93b68018ed008e3c61a8cf76c47e33ee470a23d371d32bdbbd312c9d68cb3c5242458944e83e2388a35a9ea280189f560b739a5d170a644450724a29e81d726317e4616cc19cb30ed205ec87f33c5298c9dcae954c0b0017cb0524047668446918862a94c0286f2223fe889268e82359ab4b5973b1aecb94d37a41e40f6512692017c800a4808ecd088d2310c55298050de4447fd1124d1d046b35696b2e7635d9729a6f483c81eca24d2417541d973ab770afd00f1c2ebab6db73a09991545f59ef19a506e674a6852f0bd7a54f6b4ffee6fedd00074d2380375e5ee874bb7b1e6ec94ab9b5b7eddfe4d17afebe5f0a038696a43886a9acd9fd73b27efbc01749
theorem paid : balance P2_6.cost P2_8.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 6 10 cost :=
  Passage.glue P2_6.receipt P2_8.receipt paid
end H2_6_10
namespace H2_4_10
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000777) ++
  Ideal.unpack 335 24 (prismNat% 85000778) ++
  Ideal.unpack 336 24 (prismNat% 85000779) ++
  Ideal.unpack 336 24 (prismNat% 85000780) ++
  Ideal.unpack 336 24 (prismNat% 85000781) ++
  Ideal.unpack 337 24 (prismNat% 85000782) ++
  Ideal.unpack 336 24 (prismNat% 85000783) ++
  Ideal.unpack 338 24 (prismNat% 85000784) ++
  Ideal.unpack 338 24 (prismNat% 85000785) ++
  Ideal.unpack 335 1 0x721aa7f17bc95f5bf4f528c808284b92d7646f3114cee00e8b70d8832d76283b260be86c1877ddc01d9e
theorem paid : balance P2_4.cost H2_6_10.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 4 10 cost :=
  Passage.glue P2_4.receipt H2_6_10.receipt paid
end H2_4_10
namespace H2_0_10
def cost : Vec := Ideal.unpack 335 24 (prismNat% 85000786) ++
  Ideal.unpack 336 24 (prismNat% 85000787) ++
  Ideal.unpack 336 24 (prismNat% 85000788) ++
  Ideal.unpack 336 24 (prismNat% 85000789) ++
  Ideal.unpack 338 24 (prismNat% 85000790) ++
  Ideal.unpack 337 24 (prismNat% 85000791) ++
  Ideal.unpack 338 24 (prismNat% 85000792) ++
  Ideal.unpack 338 24 (prismNat% 85000793) ++
  Ideal.unpack 338 24 (prismNat% 85000794) ++
  Ideal.unpack 336 19 (prismNat% 85000795)
theorem paid : balance H2_0_4.cost H2_4_10.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 0 10 cost :=
  Passage.glue H2_0_4.receipt H2_4_10.receipt paid
end H2_0_10
namespace M2
def cost := H2_0_10.cost
theorem receipt : Account Trace725.result 2 3 cost :=
  Account.atom H2_0_10.receipt (by decide +kernel)
end M2
end Thomson.Radix.Fan.Pay725
