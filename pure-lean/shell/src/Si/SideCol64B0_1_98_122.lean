import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_98_122 : List Nat := [prismNat% 64000000000098,prismNat% 64000000000099,prismNat% 64000000000100,prismNat% 64000000000101,prismNat% 64000000000102,prismNat% 64000000000103,prismNat% 64000000000104,prismNat% 64000000000105,prismNat% 64000000000106,prismNat% 64000000000107,prismNat% 64000000000108,prismNat% 64000000000109,prismNat% 64000000000110,prismNat% 64000000000111,prismNat% 64000000000112,prismNat% 64000000000113,prismNat% 64000000000114,prismNat% 64000000000115,prismNat% 64000000000116,prismNat% 64000000000117,prismNat% 64000000000118,prismNat% 64000000000119,prismNat% 64000000000120,prismNat% 64000000000121]
def mass_1_98_122 : Int := Stream.word (prismNat% 64001001098122)
theorem proved_1_98_122 : Run g1 (trace g1 (zeros base)) base cols_1_98_122 mass_1_98_122 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_98_122
end
end Thomson.Prism.Route.B0.Side64
