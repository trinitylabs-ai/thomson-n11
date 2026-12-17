import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_168 : List Nat := [prismNat% 67000000010144,prismNat% 67000000010145,prismNat% 67000000010146,prismNat% 67000000010147,prismNat% 67000000010148,prismNat% 67000000010149,prismNat% 67000000010150,prismNat% 67000000010151,prismNat% 67000000010152,prismNat% 67000000010153,prismNat% 67000000010154,prismNat% 67000000010155,prismNat% 67000000010156,prismNat% 67000000010157,prismNat% 67000000010158,prismNat% 67000000010159,prismNat% 67000000010160,prismNat% 67000000010161,prismNat% 67000000010162,prismNat% 67000000010163,prismNat% 67000000010164,prismNat% 67000000010165,prismNat% 67000000010166,prismNat% 67000000010167]
def mass_2_144_168 : Int := Stream.word (prismNat% 67001012144168)
theorem proved_2_144_168 : Run g2 (trace g2 (zeros base)) base cols_2_144_168 mass_2_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_144_168
end
end Thomson.Prism.Route.B1.Side67
