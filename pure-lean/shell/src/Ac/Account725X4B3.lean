import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P4_18
def v : List UV := [
  bottle 42 (prismNat% 85063192),
  bottle 49 (prismNat% 85063193),
  bottle 42 (prismNat% 85063194)]
def w : List Nat := [
  (prismNat% 85063195),
  (prismNat% 85063196),
  (prismNat% 85063197)]
def cost : Vec := Ideal.unpack 333 25 (prismNat% 85063198) ++
  Ideal.unpack 334 25 (prismNat% 85063199) ++
  Ideal.unpack 335 25 (prismNat% 85063200) ++
  Ideal.unpack 335 25 (prismNat% 85063201) ++
  Ideal.unpack 338 25 (prismNat% 85063202) ++
  Ideal.unpack 338 25 (prismNat% 85063203) ++
  Ideal.unpack 337 16 (prismNat% 85063204)
theorem matched : tests Trace725.result 4 18 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 18) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 18 21 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_18
namespace P4_21
def v : List UV := [
  bottle 35 (prismNat% 85063205),
  bottle 42 (prismNat% 85063206),
  bottle 42 (prismNat% 85063207)]
def w : List Nat := [
  (prismNat% 85063208),
  (prismNat% 85063209),
  (prismNat% 85063210)]
def cost : Vec := Ideal.unpack 333 25 (prismNat% 85063211) ++
  Ideal.unpack 334 25 (prismNat% 85063212) ++
  Ideal.unpack 335 25 (prismNat% 85063213) ++
  Ideal.unpack 336 25 (prismNat% 85063214) ++
  Ideal.unpack 335 25 (prismNat% 85063215) ++
  Ideal.unpack 336 25 (prismNat% 85063216) ++
  Ideal.unpack 335 25 (prismNat% 85063217) ++
  Ideal.unpack 336 25 (prismNat% 85063218) ++
  Ideal.unpack 335 11 0x10b1080cac8c9960918047e77c6ea96747ce4bf58e891f50e44f3486e9bc69ac87d52e3035e5580002a49e59940067b60010bd85528f4d95450763f752fde1f4cfaece70d9ac9de3da714ce0fe9e6d0d358005440796650019ed80042f6154a3d3655141d8fdd4bf787d33ebb39c366b2778f69c53383fa79b434d60099a10b1080cac8c9960918047e77c6ea96747ce4bf58e891f50e44f3486e9bc69ac87d52e3035e5580012521e59940067b60010bd85528f4d95450763f752fde1f4cfaece70d9ac9de3da714ce0fe9e6d0d358023bc42c42032b232658246011f9df1baa59d1f392fd63a247d43913cd21ba6f1a6b21f54b8c0d795600047680ed6400b440b33008155953f8b0d085bce0cb54c0cebaa0f03d4a077ec35b34406f661f1f704c00089f4e16298e3acf14b5eb78c7e36ee936a04420de29c786faca0b25585c21ae066041857bb45ab4a700307a39efefe766be85726dc0cacba309575250964498574eb7c5b867927ef183af51f89d9298b7290e0060d0e780a5b001b3fe43a29d950ab186a3cde222125c14126ffb15f142cd720b322a7728b711b4eea0003e1d1aa4485ea8667526d8ae7c4c31ce446b929a16893ec573b09eb61e99d02b4f1b731d695ce4c4a0007b3
theorem matched : tests Trace725.result 4 21 v = true := by decide +kernel
theorem orbit : fits ((all4 4).drop 21) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 4 21 24 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P4_21
end Thomson.Radix.Fan.Pay725
