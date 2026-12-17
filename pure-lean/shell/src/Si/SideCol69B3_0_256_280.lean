import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_256_280 : List Nat := [prismNat% 69000000030256,prismNat% 69000000030257,prismNat% 69000000030258,prismNat% 69000000030259,prismNat% 69000000030260,prismNat% 69000000030261,prismNat% 69000000030262,prismNat% 69000000030263,prismNat% 69000000030264,prismNat% 69000000030265,prismNat% 69000000030266,prismNat% 69000000030267,prismNat% 69000000030268,prismNat% 69000000030269,prismNat% 69000000030270,prismNat% 69000000030271,prismNat% 69000000030272,prismNat% 69000000030273,prismNat% 69000000030274,prismNat% 69000000030275,prismNat% 69000000030276,prismNat% 69000000030277,prismNat% 69000000030278,prismNat% 69000000030279]
def mass_0_256_280 : Int := Stream.word (prismNat% 69001030256280)
theorem proved_0_256_280 : Run g0 (trace g0 (zeros base)) base cols_0_256_280 mass_0_256_280 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_256_280
end
end Thomson.Prism.Route.B3.Side69
