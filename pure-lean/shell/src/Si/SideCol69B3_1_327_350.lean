import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_327_350 : List Nat := [prismNat% 69000000030327,prismNat% 69000000030328,prismNat% 69000000030329,prismNat% 69000000030330,prismNat% 69000000030331,prismNat% 69000000030332,prismNat% 69000000030333,prismNat% 69000000030334,prismNat% 69000000030335,prismNat% 69000000030336,prismNat% 69000000030337,prismNat% 69000000030338,prismNat% 69000000030339,prismNat% 69000000030340,prismNat% 69000000030341,prismNat% 69000000030342,prismNat% 69000000030343,prismNat% 69000000030344,prismNat% 69000000030345,prismNat% 69000000030346,prismNat% 69000000030347,prismNat% 69000000030348,prismNat% 69000000030349]
def mass_1_327_350 : Int := Stream.word (prismNat% 69001031327350)
theorem proved_1_327_350 : Run g1 (trace g1 (zeros base)) base cols_1_327_350 mass_1_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_327_350
end
end Thomson.Prism.Route.B3.Side69
