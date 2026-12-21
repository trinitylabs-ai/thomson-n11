import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P16_936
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
  bottle 1 0x7fffffffffffffffffd190a8f377e85ffc51da91db03db9a8d47ff35e430f95432de44cd43b2f72cf48340fa5704740400,
  bottle 1 0x7ffffffffffffffffffdd4f1199db6fc0cfb5f22858a04566737049229b3badc603026e5e01c9a507775bdbf3ded59c000,
  bottle 1 0x8000000000000000000114088ceef36db1e272c3b10045b0b6d08a15dd9afc1496dbce3c6ccd59025df46373d40ac70000,
  bottle 1 0x7ffffffffffffffffffaef70a54a6682c4b7e42525f103be1b92ccc342419b134970a94b749e9c2f566c23606c53690000,
  bottle 1 0x7fffffffffffffffffffd49e52296ba3a927fd7dc0de22f1f4cfb8d0648a23f2eedabfdc0a13d7c68f85914d69434ca000,
  bottle 1 0x7ffffffffffffffffffed1ff33d10a74165c2900bc9965244422f4ca5823b4712f834e0266fb49c244f89463ced4de4000,
  bottle 1 0x7ffffffffffffffffffdb76752545328f379218a5ab55b50bfc242fc900f708c7423ce7db7172b32e2a99092ef76680000,
  bottle 1 0x7ffffffffffffffffffd6cd8bd145f4d1760b65d25c092e30d0fdfa77e304b0265cfe161995cc893f5d68195004abe0000,
  bottle 1 0x7ffffffffffffffffffea0842c3a35d12b2e4ecc92cd1be33a3d36e9978eab88b83b3c7cd3a371d268a861ee585cb27800,
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  bottle 1 0x8000000000000000002e11f296be25a1d791fb3cf335d0d693dcd00317dee337549a451e343a082e34a0e2f9db2076ce00]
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
  0xb6aa3009aa302daa30000000b6aa300baa3,
  0xb60010b67c1039aa40b9aa40b60010b67c102eaa4,
  0xb60020b658f039aa60b9aa60b60020b658f02eaa6,
  0xb60050b63eb039aac0b9aac0b60050b63eb02eaac,
  0xb600b0b62b2039ab70b9ab70b600b0b62b202eab7,
  0xb60160b61d2039acd0b9acd0b60160b61d202eacd,
  0xb60280b6132039af10b9af10b60280b613202eaf1,
  0xb60480b60c3039b2d0b9b2d0b60480b60c302eb2d,
  0xb60780b6078039b87039b870b60780b607800eb87,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xb6aa300000002daa3009aa30b6aa3000000002aa3]
def cost : Vec := Ideal.unpack 333 25 (prismNat% 85065148)
theorem matched : tests Trace725.result 16 936 v = true := by decide +kernel
theorem orbit : fits ((all4 16).drop 936) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 16 936 969 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P16_936
end Thomson.Radix.Fan.Pay725
