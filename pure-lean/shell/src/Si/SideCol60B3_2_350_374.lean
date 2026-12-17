import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_350_374 : List Nat := [prismNat% 60000000030350,prismNat% 60000000030351,prismNat% 60000000030352,prismNat% 60000000030353,prismNat% 60000000030354,prismNat% 60000000030355,prismNat% 60000000030356,prismNat% 60000000030357,prismNat% 60000000030358,prismNat% 60000000030359,prismNat% 60000000030360,prismNat% 60000000030361,prismNat% 60000000030362,prismNat% 60000000030363,prismNat% 60000000030364,prismNat% 60000000030365,prismNat% 60000000030366,prismNat% 60000000030367,prismNat% 60000000030368,prismNat% 60000000030369,prismNat% 60000000030370,prismNat% 60000000030371,prismNat% 60000000030372,prismNat% 60000000030373]
def mass_2_350_374 : Int := Stream.word (prismNat% 60001032350374)
theorem proved_2_350_374 : Run g2 (trace g2 (zeros base)) base cols_2_350_374 mass_2_350_374 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_350_374
end
end Thomson.Prism.Route.B3.Side60
