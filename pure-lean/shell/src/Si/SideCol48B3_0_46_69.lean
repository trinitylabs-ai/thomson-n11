import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_46_69 : List Nat := [prismNat% 48000000030046,prismNat% 48000000030047,prismNat% 48000000030048,prismNat% 48000000030049,prismNat% 48000000030050,prismNat% 48000000030051,prismNat% 48000000030052,prismNat% 48000000030053,prismNat% 48000000030054,prismNat% 48000000030055,prismNat% 48000000030056,prismNat% 48000000030057,prismNat% 48000000030058,prismNat% 48000000030059,prismNat% 48000000030060,prismNat% 48000000030061,prismNat% 48000000030062,prismNat% 48000000030063,prismNat% 48000000030064,prismNat% 48000000030065,prismNat% 48000000030066,prismNat% 48000000030067,prismNat% 48000000030068]
def mass_0_46_69 : Int := Stream.word (prismNat% 48001030046069)
theorem proved_0_46_69 : Run g0 (trace g0 (zeros base)) base cols_0_46_69 mass_0_46_69 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_46_69
end
end Thomson.Prism.Route.B3.Side48
