import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_98_122 : List Nat := [prismNat% 60000000000098,prismNat% 60000000000099,prismNat% 60000000000100,prismNat% 60000000000101,prismNat% 60000000000102,prismNat% 60000000000103,prismNat% 60000000000104,prismNat% 60000000000105,prismNat% 60000000000106,prismNat% 60000000000107,prismNat% 60000000000108,prismNat% 60000000000109,prismNat% 60000000000110,prismNat% 60000000000111,prismNat% 60000000000112,prismNat% 60000000000113,prismNat% 60000000000114,prismNat% 60000000000115,prismNat% 60000000000116,prismNat% 60000000000117,prismNat% 60000000000118,prismNat% 60000000000119,prismNat% 60000000000120,prismNat% 60000000000121]
def mass_2_98_122 : Int := Stream.word (prismNat% 60001002098122)
theorem proved_2_98_122 : Run g2 (trace g2 (zeros base)) base cols_2_98_122 mass_2_98_122 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_98_122
end
end Thomson.Prism.Route.B0.Side60
