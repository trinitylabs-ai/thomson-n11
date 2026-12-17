import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_144_168 : List Nat := [prismNat% 42000000010144,prismNat% 42000000010145,prismNat% 42000000010146,prismNat% 42000000010147,prismNat% 42000000010148,prismNat% 42000000010149,prismNat% 42000000010150,prismNat% 42000000010151,prismNat% 42000000010152,prismNat% 42000000010153,prismNat% 42000000010154,prismNat% 42000000010155,prismNat% 42000000010156,prismNat% 42000000010157,prismNat% 42000000010158,prismNat% 42000000010159,prismNat% 42000000010160,prismNat% 42000000010161,prismNat% 42000000010162,prismNat% 42000000010163,prismNat% 42000000010164,prismNat% 42000000010165,prismNat% 42000000010166,prismNat% 42000000010167]
def mass_0_144_168 : Int := Stream.word (prismNat% 42001010144168)
theorem proved_0_144_168 : Run g0 (trace g0 (zeros base)) base cols_0_144_168 mass_0_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_144_168
end
end Thomson.Prism.Route.B1.Side42
