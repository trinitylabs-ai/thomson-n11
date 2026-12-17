import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_350_374 : List Nat := [prismNat% 73000000030350,prismNat% 73000000030351,prismNat% 73000000030352,prismNat% 73000000030353,prismNat% 73000000030354,prismNat% 73000000030355,prismNat% 73000000030356,prismNat% 73000000030357,prismNat% 73000000030358,prismNat% 73000000030359,prismNat% 73000000030360,prismNat% 73000000030361,prismNat% 73000000030362,prismNat% 73000000030363,prismNat% 73000000030364,prismNat% 73000000030365,prismNat% 73000000030366,prismNat% 73000000030367,prismNat% 73000000030368,prismNat% 73000000030369,prismNat% 73000000030370,prismNat% 73000000030371,prismNat% 73000000030372,prismNat% 73000000030373]
def mass_0_350_374 : Int := Stream.word (prismNat% 73001030350374)
theorem proved_0_350_374 : Run g0 (trace g0 (zeros base)) base cols_0_350_374 mass_0_350_374 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_350_374
end
end Thomson.Prism.Route.B3.Side73
