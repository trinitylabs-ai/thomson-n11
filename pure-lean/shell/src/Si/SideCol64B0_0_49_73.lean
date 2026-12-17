import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_49_73 : List Nat := [prismNat% 64000000000049,prismNat% 64000000000050,prismNat% 64000000000051,prismNat% 64000000000052,prismNat% 64000000000053,prismNat% 64000000000054,prismNat% 64000000000055,prismNat% 64000000000056,prismNat% 64000000000057,prismNat% 64000000000058,prismNat% 64000000000059,prismNat% 64000000000060,prismNat% 64000000000061,prismNat% 64000000000062,prismNat% 64000000000063,prismNat% 64000000000064,prismNat% 64000000000065,prismNat% 64000000000066,prismNat% 64000000000067,prismNat% 64000000000068,prismNat% 64000000000069,prismNat% 64000000000070,prismNat% 64000000000071,prismNat% 64000000000072]
def mass_0_49_73 : Int := Stream.word (prismNat% 64001000049073)
theorem proved_0_49_73 : Run g0 (trace g0 (zeros base)) base cols_0_49_73 mass_0_49_73 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_49_73
end
end Thomson.Prism.Route.B0.Side64
