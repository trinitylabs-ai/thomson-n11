import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_350_374 : List Nat := [prismNat% 67000000030350,prismNat% 67000000030351,prismNat% 67000000030352,prismNat% 67000000030353,prismNat% 67000000030354,prismNat% 67000000030355,prismNat% 67000000030356,prismNat% 67000000030357,prismNat% 67000000030358,prismNat% 67000000030359,prismNat% 67000000030360,prismNat% 67000000030361,prismNat% 67000000030362,prismNat% 67000000030363,prismNat% 67000000030364,prismNat% 67000000030365,prismNat% 67000000030366,prismNat% 67000000030367,prismNat% 67000000030368,prismNat% 67000000030369,prismNat% 67000000030370,prismNat% 67000000030371,prismNat% 67000000030372,prismNat% 67000000030373]
def mass_2_350_374 : Int := Stream.word (prismNat% 67001032350374)
theorem proved_2_350_374 : Run g2 (trace g2 (zeros base)) base cols_2_350_374 mass_2_350_374 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_350_374
end
end Thomson.Prism.Route.B3.Side67
