import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_327_350 : List Nat := [prismNat% 42000000030327,prismNat% 42000000030328,prismNat% 42000000030329,prismNat% 42000000030330,prismNat% 42000000030331,prismNat% 42000000030332,prismNat% 42000000030333,prismNat% 42000000030334,prismNat% 42000000030335,prismNat% 42000000030336,prismNat% 42000000030337,prismNat% 42000000030338,prismNat% 42000000030339,prismNat% 42000000030340,prismNat% 42000000030341,prismNat% 42000000030342,prismNat% 42000000030343,prismNat% 42000000030344,prismNat% 42000000030345,prismNat% 42000000030346,prismNat% 42000000030347,prismNat% 42000000030348,prismNat% 42000000030349]
def mass_0_327_350 : Int := Stream.word (prismNat% 42001030327350)
theorem proved_0_327_350 : Run g0 (trace g0 (zeros base)) base cols_0_327_350 mass_0_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_327_350
end
end Thomson.Prism.Route.B3.Side42
