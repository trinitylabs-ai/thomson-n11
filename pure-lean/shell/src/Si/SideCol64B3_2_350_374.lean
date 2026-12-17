import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_350_374 : List Nat := [prismNat% 64000000030350,prismNat% 64000000030351,prismNat% 64000000030352,prismNat% 64000000030353,prismNat% 64000000030354,prismNat% 64000000030355,prismNat% 64000000030356,prismNat% 64000000030357,prismNat% 64000000030358,prismNat% 64000000030359,prismNat% 64000000030360,prismNat% 64000000030361,prismNat% 64000000030362,prismNat% 64000000030363,prismNat% 64000000030364,prismNat% 64000000030365,prismNat% 64000000030366,prismNat% 64000000030367,prismNat% 64000000030368,prismNat% 64000000030369,prismNat% 64000000030370,prismNat% 64000000030371,prismNat% 64000000030372,prismNat% 64000000030373]
def mass_2_350_374 : Int := Stream.word (prismNat% 64001032350374)
theorem proved_2_350_374 : Run g2 (trace g2 (zeros base)) base cols_2_350_374 mass_2_350_374 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_350_374
end
end Thomson.Prism.Route.B3.Side64
