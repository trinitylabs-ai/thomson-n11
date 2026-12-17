import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_120 : List Nat := [prismNat% 73000000010096,prismNat% 73000000010097,prismNat% 73000000010098,prismNat% 73000000010099,prismNat% 73000000010100,prismNat% 73000000010101,prismNat% 73000000010102,prismNat% 73000000010103,prismNat% 73000000010104,prismNat% 73000000010105,prismNat% 73000000010106,prismNat% 73000000010107,prismNat% 73000000010108,prismNat% 73000000010109,prismNat% 73000000010110,prismNat% 73000000010111,prismNat% 73000000010112,prismNat% 73000000010113,prismNat% 73000000010114,prismNat% 73000000010115,prismNat% 73000000010116,prismNat% 73000000010117,prismNat% 73000000010118,prismNat% 73000000010119]
def mass_2_96_120 : Int := Stream.word (prismNat% 73001012096120)
theorem proved_2_96_120 : Run g2 (trace g2 (zeros base)) base cols_2_96_120 mass_2_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_96_120
end
end Thomson.Prism.Route.B1.Side73
