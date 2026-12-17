import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_96_120 : List Nat := [prismNat% 64000000020096,prismNat% 64000000020097,prismNat% 64000000020098,prismNat% 64000000020099,prismNat% 64000000020100,prismNat% 64000000020101,prismNat% 64000000020102,prismNat% 64000000020103,prismNat% 64000000020104,prismNat% 64000000020105,prismNat% 64000000020106,prismNat% 64000000020107,prismNat% 64000000020108,prismNat% 64000000020109,prismNat% 64000000020110,prismNat% 64000000020111,prismNat% 64000000020112,prismNat% 64000000020113,prismNat% 64000000020114,prismNat% 64000000020115,prismNat% 64000000020116,prismNat% 64000000020117,prismNat% 64000000020118,prismNat% 64000000020119]
def mass_0_96_120 : Int := Stream.word (prismNat% 64001020096120)
theorem proved_0_96_120 : Run g0 (trace g0 (zeros base)) base cols_0_96_120 mass_0_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_96_120
end
end Thomson.Prism.Route.B2.Side64
