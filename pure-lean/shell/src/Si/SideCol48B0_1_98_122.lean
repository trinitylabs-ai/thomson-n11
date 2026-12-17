import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_98_122 : List Nat := [prismNat% 48000000000098,prismNat% 48000000000099,prismNat% 48000000000100,prismNat% 48000000000101,prismNat% 48000000000102,prismNat% 48000000000103,prismNat% 48000000000104,prismNat% 48000000000105,prismNat% 48000000000106,prismNat% 48000000000107,prismNat% 48000000000108,prismNat% 48000000000109,prismNat% 48000000000110,prismNat% 48000000000111,prismNat% 48000000000112,prismNat% 48000000000113,prismNat% 48000000000114,prismNat% 48000000000115,prismNat% 48000000000116,prismNat% 48000000000117,prismNat% 48000000000118,prismNat% 48000000000119,prismNat% 48000000000120,prismNat% 48000000000121]
def mass_1_98_122 : Int := Stream.word (prismNat% 48001001098122)
theorem proved_1_98_122 : Run g1 (trace g1 (zeros base)) base cols_1_98_122 mass_1_98_122 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_98_122
end
end Thomson.Prism.Route.B0.Side48
