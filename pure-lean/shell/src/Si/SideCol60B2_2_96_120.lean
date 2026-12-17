import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_120 : List Nat := [prismNat% 60000000020096,prismNat% 60000000020097,prismNat% 60000000020098,prismNat% 60000000020099,prismNat% 60000000020100,prismNat% 60000000020101,prismNat% 60000000020102,prismNat% 60000000020103,prismNat% 60000000020104,prismNat% 60000000020105,prismNat% 60000000020106,prismNat% 60000000020107,prismNat% 60000000020108,prismNat% 60000000020109,prismNat% 60000000020110,prismNat% 60000000020111,prismNat% 60000000020112,prismNat% 60000000020113,prismNat% 60000000020114,prismNat% 60000000020115,prismNat% 60000000020116,prismNat% 60000000020117,prismNat% 60000000020118,prismNat% 60000000020119]
def mass_2_96_120 : Int := Stream.word (prismNat% 60001022096120)
theorem proved_2_96_120 : Run g2 (trace g2 (zeros base)) base cols_2_96_120 mass_2_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_96_120
end
end Thomson.Prism.Route.B2.Side60
