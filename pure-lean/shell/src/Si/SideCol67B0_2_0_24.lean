import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_24 : List Nat := [prismNat% 67000000000000,prismNat% 67000000000001,prismNat% 67000000000002,prismNat% 67000000000003,prismNat% 67000000000004,prismNat% 67000000000005,prismNat% 67000000000006,prismNat% 67000000000007,prismNat% 67000000000008,prismNat% 67000000000009,prismNat% 67000000000010,prismNat% 67000000000011,prismNat% 67000000000012,prismNat% 67000000000013,prismNat% 67000000000014,prismNat% 67000000000015,prismNat% 67000000000016,prismNat% 67000000000017,prismNat% 67000000000018,prismNat% 67000000000019,prismNat% 67000000000020,prismNat% 67000000000021,prismNat% 67000000000022,prismNat% 67000000000023]
def mass_2_0_24 : Int := Stream.word (prismNat% 67001002000024)
theorem proved_2_0_24 : Run g2 (trace g2 (zeros base)) base cols_2_0_24 mass_2_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_24
end
end Thomson.Prism.Route.B0.Side67
