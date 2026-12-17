import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_303_327 : List Nat := [prismNat% 60000000030303,prismNat% 60000000030304,prismNat% 60000000030305,prismNat% 60000000030306,prismNat% 60000000030307,prismNat% 60000000030308,prismNat% 60000000030309,prismNat% 60000000030310,prismNat% 60000000030311,prismNat% 60000000030312,prismNat% 60000000030313,prismNat% 60000000030314,prismNat% 60000000030315,prismNat% 60000000030316,prismNat% 60000000030317,prismNat% 60000000030318,prismNat% 60000000030319,prismNat% 60000000030320,prismNat% 60000000030321,prismNat% 60000000030322,prismNat% 60000000030323,prismNat% 60000000030324,prismNat% 60000000030325,prismNat% 60000000030326]
def mass_2_303_327 : Int := Stream.word (prismNat% 60001032303327)
theorem proved_2_303_327 : Run g2 (trace g2 (zeros base)) base cols_2_303_327 mass_2_303_327 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_303_327
end
end Thomson.Prism.Route.B3.Side60
