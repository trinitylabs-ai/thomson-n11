import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_96_120 : List Nat := [prismNat% 42000000010096,prismNat% 42000000010097,prismNat% 42000000010098,prismNat% 42000000010099,prismNat% 42000000010100,prismNat% 42000000010101,prismNat% 42000000010102,prismNat% 42000000010103,prismNat% 42000000010104,prismNat% 42000000010105,prismNat% 42000000010106,prismNat% 42000000010107,prismNat% 42000000010108,prismNat% 42000000010109,prismNat% 42000000010110,prismNat% 42000000010111,prismNat% 42000000010112,prismNat% 42000000010113,prismNat% 42000000010114,prismNat% 42000000010115,prismNat% 42000000010116,prismNat% 42000000010117,prismNat% 42000000010118,prismNat% 42000000010119]
def mass_2_96_120 : Int := Stream.word (prismNat% 42001012096120)
theorem proved_2_96_120 : Run g2 (trace g2 (zeros base)) base cols_2_96_120 mass_2_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_96_120
end
end Thomson.Prism.Route.B1.Side42
