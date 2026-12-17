import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_49_73 : List Nat := [prismNat% 42000000000049,prismNat% 42000000000050,prismNat% 42000000000051,prismNat% 42000000000052,prismNat% 42000000000053,prismNat% 42000000000054,prismNat% 42000000000055,prismNat% 42000000000056,prismNat% 42000000000057,prismNat% 42000000000058,prismNat% 42000000000059,prismNat% 42000000000060,prismNat% 42000000000061,prismNat% 42000000000062,prismNat% 42000000000063,prismNat% 42000000000064,prismNat% 42000000000065,prismNat% 42000000000066,prismNat% 42000000000067,prismNat% 42000000000068,prismNat% 42000000000069,prismNat% 42000000000070,prismNat% 42000000000071,prismNat% 42000000000072]
def mass_2_49_73 : Int := Stream.word (prismNat% 42001002049073)
theorem proved_2_49_73 : Run g2 (trace g2 (zeros base)) base cols_2_49_73 mass_2_49_73 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_49_73
end
end Thomson.Prism.Route.B0.Side42
