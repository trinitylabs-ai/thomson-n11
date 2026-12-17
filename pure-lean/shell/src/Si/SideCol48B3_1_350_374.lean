import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_350_374 : List Nat := [prismNat% 48000000030350,prismNat% 48000000030351,prismNat% 48000000030352,prismNat% 48000000030353,prismNat% 48000000030354,prismNat% 48000000030355,prismNat% 48000000030356,prismNat% 48000000030357,prismNat% 48000000030358,prismNat% 48000000030359,prismNat% 48000000030360,prismNat% 48000000030361,prismNat% 48000000030362,prismNat% 48000000030363,prismNat% 48000000030364,prismNat% 48000000030365,prismNat% 48000000030366,prismNat% 48000000030367,prismNat% 48000000030368,prismNat% 48000000030369,prismNat% 48000000030370,prismNat% 48000000030371,prismNat% 48000000030372,prismNat% 48000000030373]
def mass_1_350_374 : Int := Stream.word (prismNat% 48001031350374)
theorem proved_1_350_374 : Run g1 (trace g1 (zeros base)) base cols_1_350_374 mass_1_350_374 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_350_374
end
end Thomson.Prism.Route.B3.Side48
