import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_168 : List Nat := [prismNat% 48000000010144,prismNat% 48000000010145,prismNat% 48000000010146,prismNat% 48000000010147,prismNat% 48000000010148,prismNat% 48000000010149,prismNat% 48000000010150,prismNat% 48000000010151,prismNat% 48000000010152,prismNat% 48000000010153,prismNat% 48000000010154,prismNat% 48000000010155,prismNat% 48000000010156,prismNat% 48000000010157,prismNat% 48000000010158,prismNat% 48000000010159,prismNat% 48000000010160,prismNat% 48000000010161,prismNat% 48000000010162,prismNat% 48000000010163,prismNat% 48000000010164,prismNat% 48000000010165,prismNat% 48000000010166,prismNat% 48000000010167]
def mass_2_144_168 : Int := Stream.word (prismNat% 48001012144168)
theorem proved_2_144_168 : Run g2 (trace g2 (zeros base)) base cols_2_144_168 mass_2_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_144_168
end
end Thomson.Prism.Route.B1.Side48
