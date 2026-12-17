import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_48_72 : List Nat := [prismNat% 69000000020048,prismNat% 69000000020049,prismNat% 69000000020050,prismNat% 69000000020051,prismNat% 69000000020052,prismNat% 69000000020053,prismNat% 69000000020054,prismNat% 69000000020055,prismNat% 69000000020056,prismNat% 69000000020057,prismNat% 69000000020058,prismNat% 69000000020059,prismNat% 69000000020060,prismNat% 69000000020061,prismNat% 69000000020062,prismNat% 69000000020063,prismNat% 69000000020064,prismNat% 69000000020065,prismNat% 69000000020066,prismNat% 69000000020067,prismNat% 69000000020068,prismNat% 69000000020069,prismNat% 69000000020070,prismNat% 69000000020071]
def mass_0_48_72 : Int := Stream.word (prismNat% 69001020048072)
theorem proved_0_48_72 : Run g0 (trace g0 (zeros base)) base cols_0_48_72 mass_0_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_48_72
end
end Thomson.Prism.Route.B2.Side69
