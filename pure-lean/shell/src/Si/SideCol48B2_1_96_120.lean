import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_120 : List Nat := [prismNat% 48000000020096,prismNat% 48000000020097,prismNat% 48000000020098,prismNat% 48000000020099,prismNat% 48000000020100,prismNat% 48000000020101,prismNat% 48000000020102,prismNat% 48000000020103,prismNat% 48000000020104,prismNat% 48000000020105,prismNat% 48000000020106,prismNat% 48000000020107,prismNat% 48000000020108,prismNat% 48000000020109,prismNat% 48000000020110,prismNat% 48000000020111,prismNat% 48000000020112,prismNat% 48000000020113,prismNat% 48000000020114,prismNat% 48000000020115,prismNat% 48000000020116,prismNat% 48000000020117,prismNat% 48000000020118,prismNat% 48000000020119]
def mass_1_96_120 : Int := Stream.word (prismNat% 48001021096120)
theorem proved_1_96_120 : Run g1 (trace g1 (zeros base)) base cols_1_96_120 mass_1_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_96_120
end
end Thomson.Prism.Route.B2.Side48
