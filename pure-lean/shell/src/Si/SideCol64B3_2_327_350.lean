import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_327_350 : List Nat := [prismNat% 64000000030327,prismNat% 64000000030328,prismNat% 64000000030329,prismNat% 64000000030330,prismNat% 64000000030331,prismNat% 64000000030332,prismNat% 64000000030333,prismNat% 64000000030334,prismNat% 64000000030335,prismNat% 64000000030336,prismNat% 64000000030337,prismNat% 64000000030338,prismNat% 64000000030339,prismNat% 64000000030340,prismNat% 64000000030341,prismNat% 64000000030342,prismNat% 64000000030343,prismNat% 64000000030344,prismNat% 64000000030345,prismNat% 64000000030346,prismNat% 64000000030347,prismNat% 64000000030348,prismNat% 64000000030349]
def mass_2_327_350 : Int := Stream.word (prismNat% 64001032327350)
theorem proved_2_327_350 : Run g2 (trace g2 (zeros base)) base cols_2_327_350 mass_2_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_327_350
end
end Thomson.Prism.Route.B3.Side64
