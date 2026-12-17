import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_303_327 : List Nat := [prismNat% 48000000030303,prismNat% 48000000030304,prismNat% 48000000030305,prismNat% 48000000030306,prismNat% 48000000030307,prismNat% 48000000030308,prismNat% 48000000030309,prismNat% 48000000030310,prismNat% 48000000030311,prismNat% 48000000030312,prismNat% 48000000030313,prismNat% 48000000030314,prismNat% 48000000030315,prismNat% 48000000030316,prismNat% 48000000030317,prismNat% 48000000030318,prismNat% 48000000030319,prismNat% 48000000030320,prismNat% 48000000030321,prismNat% 48000000030322,prismNat% 48000000030323,prismNat% 48000000030324,prismNat% 48000000030325,prismNat% 48000000030326]
def mass_2_303_327 : Int := Stream.word (prismNat% 48001032303327)
theorem proved_2_303_327 : Run g2 (trace g2 (zeros base)) base cols_2_303_327 mass_2_303_327 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_303_327
end
end Thomson.Prism.Route.B3.Side48
