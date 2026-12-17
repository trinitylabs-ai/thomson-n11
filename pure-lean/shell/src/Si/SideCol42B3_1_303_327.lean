import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_303_327 : List Nat := [prismNat% 42000000030303,prismNat% 42000000030304,prismNat% 42000000030305,prismNat% 42000000030306,prismNat% 42000000030307,prismNat% 42000000030308,prismNat% 42000000030309,prismNat% 42000000030310,prismNat% 42000000030311,prismNat% 42000000030312,prismNat% 42000000030313,prismNat% 42000000030314,prismNat% 42000000030315,prismNat% 42000000030316,prismNat% 42000000030317,prismNat% 42000000030318,prismNat% 42000000030319,prismNat% 42000000030320,prismNat% 42000000030321,prismNat% 42000000030322,prismNat% 42000000030323,prismNat% 42000000030324,prismNat% 42000000030325,prismNat% 42000000030326]
def mass_1_303_327 : Int := Stream.word (prismNat% 42001031303327)
theorem proved_1_303_327 : Run g1 (trace g1 (zeros base)) base cols_1_303_327 mass_1_303_327 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_303_327
end
end Thomson.Prism.Route.B3.Side42
