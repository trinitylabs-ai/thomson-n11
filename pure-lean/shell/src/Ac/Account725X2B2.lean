import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P2_8
def v : List UV := [
  bottle 56 (prismNat% 85063013),
  bottle 49 (prismNat% 85063014)]
def w : List Nat := [
  (prismNat% 85063015),
  (prismNat% 85063016)]
def cost : Vec := Ideal.unpack 337 25 (prismNat% 85063017) ++
  Ideal.unpack 334 25 (prismNat% 85063018) ++
  Ideal.unpack 334 25 (prismNat% 85063019) ++
  Ideal.unpack 335 25 (prismNat% 85063020) ++
  Ideal.unpack 334 25 (prismNat% 85063021) ++
  Ideal.unpack 335 25 (prismNat% 85063022) ++
  Ideal.unpack 335 10 0x217c90faf0ecad1640b547cbf69f2bc1097d928d8ee2c7a0f3019e2bd1d7240ce4c0427f199540c00d0210be487d7876568b205aa3e5fb4f95e084bec946c77163d07980cf15e8eb92067260213f8ccaa0601984560b739a5d170a644450724a29e81d726317e4616cc19cb30ed205ec87f33c5298c9dcae954c0b002f9672a8d1a88a77371ace097f22f75db5ffe35f0712be04d158de008d54abcca84d84aa9845bcd9b9805f201caa346a229dcdc6b3825fc8bdd76d7ff8d7c1c4af813456378023552af32a13612aa6116f366e60baa0ecb9d5bb857e8078e175d5b6db9d04cc8aa2facf78cd283733a53429785ebd2a7b5a7ff737f6e80074d0e1d0e38bb19ce954a086de4d39d1f363470e141df69fdeb0a1757d9d639d92b5257a32beb934b802df25fa35660047727f334ecef60ab15c5020bd2e6dfcd46c3981d835faccea1722d2aab2b0fa260efe05aec121162b43608f2038609b8c649d074f23c4fc871368f976d8e9d2dc79aec6a07e23dbe3a6d0f7e60b36989954e79b04a7f6dc94dc390760dc797e6149ad72ddda11d0a755b497dc961e9a942a66292a29c015a7
theorem matched : tests Trace725.result 2 8 v = true := by decide +kernel
theorem orbit : fits ((all4 2).drop 8) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 2 8 10 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P2_8
end Thomson.Radix.Fan.Pay725
