import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_168 : List Nat := [prismNat% 64000000010144,prismNat% 64000000010145,prismNat% 64000000010146,prismNat% 64000000010147,prismNat% 64000000010148,prismNat% 64000000010149,prismNat% 64000000010150,prismNat% 64000000010151,prismNat% 64000000010152,prismNat% 64000000010153,prismNat% 64000000010154,prismNat% 64000000010155,prismNat% 64000000010156,prismNat% 64000000010157,prismNat% 64000000010158,prismNat% 64000000010159,prismNat% 64000000010160,prismNat% 64000000010161,prismNat% 64000000010162,prismNat% 64000000010163,prismNat% 64000000010164,prismNat% 64000000010165,prismNat% 64000000010166,prismNat% 64000000010167]
def mass_2_144_168 : Int := Stream.word (prismNat% 64001012144168)
theorem proved_2_144_168 : Run g2 (trace g2 (zeros base)) base cols_2_144_168 mass_2_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_144_168
end
end Thomson.Prism.Route.B1.Side64
