import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_48_72 : List Nat := [prismNat% 60000000020048,prismNat% 60000000020049,prismNat% 60000000020050,prismNat% 60000000020051,prismNat% 60000000020052,prismNat% 60000000020053,prismNat% 60000000020054,prismNat% 60000000020055,prismNat% 60000000020056,prismNat% 60000000020057,prismNat% 60000000020058,prismNat% 60000000020059,prismNat% 60000000020060,prismNat% 60000000020061,prismNat% 60000000020062,prismNat% 60000000020063,prismNat% 60000000020064,prismNat% 60000000020065,prismNat% 60000000020066,prismNat% 60000000020067,prismNat% 60000000020068,prismNat% 60000000020069,prismNat% 60000000020070,prismNat% 60000000020071]
def mass_2_48_72 : Int := Stream.word (prismNat% 60001022048072)
theorem proved_2_48_72 : Run g2 (trace g2 (zeros base)) base cols_2_48_72 mass_2_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_48_72
end
end Thomson.Prism.Route.B2.Side60
