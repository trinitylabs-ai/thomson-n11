import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_120 : List Nat := [prismNat% 73000000020096,prismNat% 73000000020097,prismNat% 73000000020098,prismNat% 73000000020099,prismNat% 73000000020100,prismNat% 73000000020101,prismNat% 73000000020102,prismNat% 73000000020103,prismNat% 73000000020104,prismNat% 73000000020105,prismNat% 73000000020106,prismNat% 73000000020107,prismNat% 73000000020108,prismNat% 73000000020109,prismNat% 73000000020110,prismNat% 73000000020111,prismNat% 73000000020112,prismNat% 73000000020113,prismNat% 73000000020114,prismNat% 73000000020115,prismNat% 73000000020116,prismNat% 73000000020117,prismNat% 73000000020118,prismNat% 73000000020119]
def mass_2_96_120 : Int := Stream.word (prismNat% 73001022096120)
theorem proved_2_96_120 : Run g2 (trace g2 (zeros base)) base cols_2_96_120 mass_2_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_96_120
end
end Thomson.Prism.Route.B2.Side73
