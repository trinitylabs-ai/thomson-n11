import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P15_780
def v : List UV := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  bottle 1 0x7fffffffffffffffffee2455913280be6b8bd9f51bd12c75b37c3ff7874094e58d137d2d135908a7ca1d96668c02bb0000,
  bottle 1 0x800000000000000000030c5840eb79b64c2d329176c4371fb2269be42cee1090acffdda2a38981d53b828936d474df0000,
  bottle 1 0x7ffffffffffffffffffecc5e08a1d5f7003abf306ed2f0b59c24e60d33c86f93aafffd60f287a6127fee2c814672c7c000,
  bottle 1 0x7fffffffffffffffffffe51f8261681a10461481274e73ba52cb40f898a24fc26a18771b88ad259e3fc4ac856241582000,
  bottle 1 0x80000000000000000000590aa8e778f9ffa8f2aab3ddc9f701243f3aee14d64d74e105513cb228e12294c47ff5e43e8000,
  bottle 1 0x8000000000000000000054c7a4027e97a72c127e07d5c0e259c6c851e18d5b8a4b22ea5ac856ec2ec4d486dabb626c4000,
  bottle 1 0x8000000000000000000067866aa16ca785f7488af2fc8a9388394dc6a7fd380df0b5d5bdeaeed35e15bdc0044bf414a000,
  bottle 1 0x7fffffffffffffffffffbf2c45d40523f8929a1898a8713903cf6e4b7b5fad582a71206407b54061e24db5b91d0b946000,
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  bottle 1 0x80000000000000000011f8121c2bd2076ce2cdafb9b19a3d65c7afbf2da2e8968fffc823b2dfe7187b649e0e99eef2b000]
def w : List Nat := [
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xb67c10097c102d7c10000000b67c100b7c1,
  0xb60010b658f0397c20b97c20b60010b658f02e7c2,
  0xb60020b63eb0397c40b97c40b60020b63eb02e7c4,
  0xb60050b62b20397ca0b97ca0b60050b62b202e7ca,
  0xb600b0b61d20397d50b97d50b600b0b61d202e7d5,
  0xb60160b61320397eb0b97eb0b60160b613202e7eb,
  0xb60280b60c303980f0b980f0b60280b60c302e80f,
  0xb60480b607803984b0b984b0b60480b607802e84b,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xb67c100000002d7c10097c10b67c10000000027c1]
def cost : Vec := Ideal.unpack 332 23 (prismNat% 85002946)
theorem matched : tests Trace725.result 15 780 v = true := by decide +kernel
theorem orbit : fits ((all4 15).drop 780) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 780 816 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P15_780
end Thomson.Radix.Fan.Pay725
