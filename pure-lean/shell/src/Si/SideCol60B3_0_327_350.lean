import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_327_350 : List Nat := [prismNat% 60000000030327,prismNat% 60000000030328,prismNat% 60000000030329,prismNat% 60000000030330,prismNat% 60000000030331,prismNat% 60000000030332,prismNat% 60000000030333,prismNat% 60000000030334,prismNat% 60000000030335,prismNat% 60000000030336,prismNat% 60000000030337,prismNat% 60000000030338,prismNat% 60000000030339,prismNat% 60000000030340,prismNat% 60000000030341,prismNat% 60000000030342,prismNat% 60000000030343,prismNat% 60000000030344,prismNat% 60000000030345,prismNat% 60000000030346,prismNat% 60000000030347,prismNat% 60000000030348,prismNat% 60000000030349]
def mass_0_327_350 : Int := Stream.word (prismNat% 60001030327350)
theorem proved_0_327_350 : Run g0 (trace g0 (zeros base)) base cols_0_327_350 mass_0_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_327_350
end
end Thomson.Prism.Route.B3.Side60
