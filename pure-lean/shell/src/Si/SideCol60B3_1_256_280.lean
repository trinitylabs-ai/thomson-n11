import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_256_280 : List Nat := [prismNat% 60000000030256,prismNat% 60000000030257,prismNat% 60000000030258,prismNat% 60000000030259,prismNat% 60000000030260,prismNat% 60000000030261,prismNat% 60000000030262,prismNat% 60000000030263,prismNat% 60000000030264,prismNat% 60000000030265,prismNat% 60000000030266,prismNat% 60000000030267,prismNat% 60000000030268,prismNat% 60000000030269,prismNat% 60000000030270,prismNat% 60000000030271,prismNat% 60000000030272,prismNat% 60000000030273,prismNat% 60000000030274,prismNat% 60000000030275,prismNat% 60000000030276,prismNat% 60000000030277,prismNat% 60000000030278,prismNat% 60000000030279]
def mass_1_256_280 : Int := Stream.word (prismNat% 60001031256280)
theorem proved_1_256_280 : Run g1 (trace g1 (zeros base)) base cols_1_256_280 mass_1_256_280 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_256_280
end
end Thomson.Prism.Route.B3.Side60
