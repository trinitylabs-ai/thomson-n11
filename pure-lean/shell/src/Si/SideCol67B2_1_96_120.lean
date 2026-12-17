import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_120 : List Nat := [prismNat% 67000000020096,prismNat% 67000000020097,prismNat% 67000000020098,prismNat% 67000000020099,prismNat% 67000000020100,prismNat% 67000000020101,prismNat% 67000000020102,prismNat% 67000000020103,prismNat% 67000000020104,prismNat% 67000000020105,prismNat% 67000000020106,prismNat% 67000000020107,prismNat% 67000000020108,prismNat% 67000000020109,prismNat% 67000000020110,prismNat% 67000000020111,prismNat% 67000000020112,prismNat% 67000000020113,prismNat% 67000000020114,prismNat% 67000000020115,prismNat% 67000000020116,prismNat% 67000000020117,prismNat% 67000000020118,prismNat% 67000000020119]
def mass_1_96_120 : Int := Stream.word (prismNat% 67001021096120)
theorem proved_1_96_120 : Run g1 (trace g1 (zeros base)) base cols_1_96_120 mass_1_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_96_120
end
end Thomson.Prism.Route.B2.Side67
