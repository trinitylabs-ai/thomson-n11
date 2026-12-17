import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_144_168 : List Nat := [prismNat% 60000000010144,prismNat% 60000000010145,prismNat% 60000000010146,prismNat% 60000000010147,prismNat% 60000000010148,prismNat% 60000000010149,prismNat% 60000000010150,prismNat% 60000000010151,prismNat% 60000000010152,prismNat% 60000000010153,prismNat% 60000000010154,prismNat% 60000000010155,prismNat% 60000000010156,prismNat% 60000000010157,prismNat% 60000000010158,prismNat% 60000000010159,prismNat% 60000000010160,prismNat% 60000000010161,prismNat% 60000000010162,prismNat% 60000000010163,prismNat% 60000000010164,prismNat% 60000000010165,prismNat% 60000000010166,prismNat% 60000000010167]
def mass_1_144_168 : Int := Stream.word (prismNat% 60001011144168)
theorem proved_1_144_168 : Run g1 (trace g1 (zeros base)) base cols_1_144_168 mass_1_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_144_168
end
end Thomson.Prism.Route.B1.Side60
