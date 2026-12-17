import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_48_72 : List Nat := [prismNat% 67000000020048,prismNat% 67000000020049,prismNat% 67000000020050,prismNat% 67000000020051,prismNat% 67000000020052,prismNat% 67000000020053,prismNat% 67000000020054,prismNat% 67000000020055,prismNat% 67000000020056,prismNat% 67000000020057,prismNat% 67000000020058,prismNat% 67000000020059,prismNat% 67000000020060,prismNat% 67000000020061,prismNat% 67000000020062,prismNat% 67000000020063,prismNat% 67000000020064,prismNat% 67000000020065,prismNat% 67000000020066,prismNat% 67000000020067,prismNat% 67000000020068,prismNat% 67000000020069,prismNat% 67000000020070,prismNat% 67000000020071]
def mass_1_48_72 : Int := Stream.word (prismNat% 67001021048072)
theorem proved_1_48_72 : Run g1 (trace g1 (zeros base)) base cols_1_48_72 mass_1_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_48_72
end
end Thomson.Prism.Route.B2.Side67
