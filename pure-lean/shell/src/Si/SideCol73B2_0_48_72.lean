import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_48_72 : List Nat := [prismNat% 73000000020048,prismNat% 73000000020049,prismNat% 73000000020050,prismNat% 73000000020051,prismNat% 73000000020052,prismNat% 73000000020053,prismNat% 73000000020054,prismNat% 73000000020055,prismNat% 73000000020056,prismNat% 73000000020057,prismNat% 73000000020058,prismNat% 73000000020059,prismNat% 73000000020060,prismNat% 73000000020061,prismNat% 73000000020062,prismNat% 73000000020063,prismNat% 73000000020064,prismNat% 73000000020065,prismNat% 73000000020066,prismNat% 73000000020067,prismNat% 73000000020068,prismNat% 73000000020069,prismNat% 73000000020070,prismNat% 73000000020071]
def mass_0_48_72 : Int := Stream.word (prismNat% 73001020048072)
theorem proved_0_48_72 : Run g0 (trace g0 (zeros base)) base cols_0_48_72 mass_0_48_72 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_48_72
end
end Thomson.Prism.Route.B2.Side73
