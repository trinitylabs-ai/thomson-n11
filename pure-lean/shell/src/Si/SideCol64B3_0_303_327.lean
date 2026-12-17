import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_303_327 : List Nat := [prismNat% 64000000030303,prismNat% 64000000030304,prismNat% 64000000030305,prismNat% 64000000030306,prismNat% 64000000030307,prismNat% 64000000030308,prismNat% 64000000030309,prismNat% 64000000030310,prismNat% 64000000030311,prismNat% 64000000030312,prismNat% 64000000030313,prismNat% 64000000030314,prismNat% 64000000030315,prismNat% 64000000030316,prismNat% 64000000030317,prismNat% 64000000030318,prismNat% 64000000030319,prismNat% 64000000030320,prismNat% 64000000030321,prismNat% 64000000030322,prismNat% 64000000030323,prismNat% 64000000030324,prismNat% 64000000030325,prismNat% 64000000030326]
def mass_0_303_327 : Int := Stream.word (prismNat% 64001030303327)
theorem proved_0_303_327 : Run g0 (trace g0 (zeros base)) base cols_0_303_327 mass_0_303_327 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_303_327
end
end Thomson.Prism.Route.B3.Side64
