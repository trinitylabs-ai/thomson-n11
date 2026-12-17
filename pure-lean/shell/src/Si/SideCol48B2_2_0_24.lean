import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_24 : List Nat := [prismNat% 48000000020000,prismNat% 48000000020001,prismNat% 48000000020002,prismNat% 48000000020003,prismNat% 48000000020004,prismNat% 48000000020005,prismNat% 48000000020006,prismNat% 48000000020007,prismNat% 48000000020008,prismNat% 48000000020009,prismNat% 48000000020010,prismNat% 48000000020011,prismNat% 48000000020012,prismNat% 48000000020013,prismNat% 48000000020014,prismNat% 48000000020015,prismNat% 48000000020016,prismNat% 48000000020017,prismNat% 48000000020018,prismNat% 48000000020019,prismNat% 48000000020020,prismNat% 48000000020021,prismNat% 48000000020022,prismNat% 48000000020023]
def mass_2_0_24 : Int := Stream.word (prismNat% 48001022000024)
theorem proved_2_0_24 : Run g2 (trace g2 (zeros base)) base cols_2_0_24 mass_2_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_24
end
end Thomson.Prism.Route.B2.Side48
