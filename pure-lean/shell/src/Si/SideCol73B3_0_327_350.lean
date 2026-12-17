import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_327_350 : List Nat := [prismNat% 73000000030327,prismNat% 73000000030328,prismNat% 73000000030329,prismNat% 73000000030330,prismNat% 73000000030331,prismNat% 73000000030332,prismNat% 73000000030333,prismNat% 73000000030334,prismNat% 73000000030335,prismNat% 73000000030336,prismNat% 73000000030337,prismNat% 73000000030338,prismNat% 73000000030339,prismNat% 73000000030340,prismNat% 73000000030341,prismNat% 73000000030342,prismNat% 73000000030343,prismNat% 73000000030344,prismNat% 73000000030345,prismNat% 73000000030346,prismNat% 73000000030347,prismNat% 73000000030348,prismNat% 73000000030349]
def mass_0_327_350 : Int := Stream.word (prismNat% 73001030327350)
theorem proved_0_327_350 : Run g0 (trace g0 (zeros base)) base cols_0_327_350 mass_0_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_327_350
end
end Thomson.Prism.Route.B3.Side73
