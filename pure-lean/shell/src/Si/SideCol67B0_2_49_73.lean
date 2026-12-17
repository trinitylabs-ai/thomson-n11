import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_49_73 : List Nat := [prismNat% 67000000000049,prismNat% 67000000000050,prismNat% 67000000000051,prismNat% 67000000000052,prismNat% 67000000000053,prismNat% 67000000000054,prismNat% 67000000000055,prismNat% 67000000000056,prismNat% 67000000000057,prismNat% 67000000000058,prismNat% 67000000000059,prismNat% 67000000000060,prismNat% 67000000000061,prismNat% 67000000000062,prismNat% 67000000000063,prismNat% 67000000000064,prismNat% 67000000000065,prismNat% 67000000000066,prismNat% 67000000000067,prismNat% 67000000000068,prismNat% 67000000000069,prismNat% 67000000000070,prismNat% 67000000000071,prismNat% 67000000000072]
def mass_2_49_73 : Int := Stream.word (prismNat% 67001002049073)
theorem proved_2_49_73 : Run g2 (trace g2 (zeros base)) base cols_2_49_73 mass_2_49_73 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_49_73
end
end Thomson.Prism.Route.B0.Side67
