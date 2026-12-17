import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_23 : List Nat := [prismNat% 48000000030000,prismNat% 48000000030001,prismNat% 48000000030002,prismNat% 48000000030003,prismNat% 48000000030004,prismNat% 48000000030005,prismNat% 48000000030006,prismNat% 48000000030007,prismNat% 48000000030008,prismNat% 48000000030009,prismNat% 48000000030010,prismNat% 48000000030011,prismNat% 48000000030012,prismNat% 48000000030013,prismNat% 48000000030014,prismNat% 48000000030015,prismNat% 48000000030016,prismNat% 48000000030017,prismNat% 48000000030018,prismNat% 48000000030019,prismNat% 48000000030020,prismNat% 48000000030021,prismNat% 48000000030022]
def mass_2_0_23 : Int := Stream.word (prismNat% 48001032000023)
theorem proved_2_0_23 : Run g2 (trace g2 (zeros base)) base cols_2_0_23 mass_2_0_23 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_23
end
end Thomson.Prism.Route.B3.Side48
