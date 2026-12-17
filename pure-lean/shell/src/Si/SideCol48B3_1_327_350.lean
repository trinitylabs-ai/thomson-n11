import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_327_350 : List Nat := [prismNat% 48000000030327,prismNat% 48000000030328,prismNat% 48000000030329,prismNat% 48000000030330,prismNat% 48000000030331,prismNat% 48000000030332,prismNat% 48000000030333,prismNat% 48000000030334,prismNat% 48000000030335,prismNat% 48000000030336,prismNat% 48000000030337,prismNat% 48000000030338,prismNat% 48000000030339,prismNat% 48000000030340,prismNat% 48000000030341,prismNat% 48000000030342,prismNat% 48000000030343,prismNat% 48000000030344,prismNat% 48000000030345,prismNat% 48000000030346,prismNat% 48000000030347,prismNat% 48000000030348,prismNat% 48000000030349]
def mass_1_327_350 : Int := Stream.word (prismNat% 48001031327350)
theorem proved_1_327_350 : Run g1 (trace g1 (zeros base)) base cols_1_327_350 mass_1_327_350 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_327_350
end
end Thomson.Prism.Route.B3.Side48
