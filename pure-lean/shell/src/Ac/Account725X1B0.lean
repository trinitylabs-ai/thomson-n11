import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P1_0
def v : List UV := [
  bottle 64 (prismNat% 85062953),
  bottle 56 (prismNat% 85062954)]
def w : List Nat := [
  (prismNat% 85062955),
  (prismNat% 85062956)]
def cost : Vec := Ideal.unpack 334 25 (prismNat% 85062957) ++
  Ideal.unpack 337 25 (prismNat% 85062958) ++
  Ideal.unpack 337 25 (prismNat% 85062959) ++
  Ideal.unpack 338 25 (prismNat% 85062960) ++
  Ideal.unpack 336 7 0x6ad004cbe699b5643932f60c5b9d988a062521ace7d8c27a54076c26e064f9473d3e169cd57137301a060d5a00997cd336ac87265ec18b73b31140c4a4359cfb184f4a80ed84dc0c9f28e7a7c2d39aae26e619841ab40132f9a66d590e4cbd8316e766228189486b39f6309e9501db09b8193e51cf4f85a7355c4dcc1929017bc72d7fa5b0bdd620b531f30cdb01eac08405f4ff747a96801a6418732e20fd4b876cd84c3d36189f92a855f21134995eedebf73f33c1866af0ca938a69112e8baa10188d15ef248216a36259cae1eee0174f12550abe4226932bddbd7ee7e67830cd5e1952714d2225d175420311a2bde49042d46c4b395c3ddc16f91faf0b57bef9c9d864e3dda971ebe3de9eddf6a6ea1d3e20bfc2f0967eca83b92a7c2f1ed40a64c216f7
theorem matched : tests Trace725.result 1 0 v = true := by decide +kernel
theorem orbit : fits ((all4 1).drop 0) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 1 0 2 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P1_0
namespace P1_2
def v : List UV := [
  bottle 56 (prismNat% 85062961),
  bottle 49 (prismNat% 85062962)]
def w : List Nat := [
  (prismNat% 85062963),
  (prismNat% 85062964)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85062965) ++
  Ideal.unpack 335 25 (prismNat% 85062966) ++
  Ideal.unpack 337 25 (prismNat% 85062967) ++
  Ideal.unpack 336 25 (prismNat% 85062968) ++
  Ideal.unpack 331 3 0x1483f5ab730afdec6ebdbcce2f948254bbd5367462761b58f441c9f248764aaf61b6a91b1712ab801d3c520fd6adcc2bf7b1baf6f338be520952ef54d9d189d86d63d10727c921d92abd86daa46c5c4aae037c8a41fad5b9857ef6375ede6717ca412a5dea9b3a313b0dac7a20e4f9243b2557b0db548d8b8955c06f7
theorem matched : tests Trace725.result 1 2 v = true := by decide +kernel
theorem orbit : fits ((all4 1).drop 2) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 1 2 4 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P1_2
end Thomson.Radix.Fan.Pay725
