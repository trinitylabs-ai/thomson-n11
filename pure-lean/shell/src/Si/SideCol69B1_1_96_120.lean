import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_120 : List Nat := [prismNat% 69000000010096,prismNat% 69000000010097,prismNat% 69000000010098,prismNat% 69000000010099,prismNat% 69000000010100,prismNat% 69000000010101,prismNat% 69000000010102,prismNat% 69000000010103,prismNat% 69000000010104,prismNat% 69000000010105,prismNat% 69000000010106,prismNat% 69000000010107,prismNat% 69000000010108,prismNat% 69000000010109,prismNat% 69000000010110,prismNat% 69000000010111,prismNat% 69000000010112,prismNat% 69000000010113,prismNat% 69000000010114,prismNat% 69000000010115,prismNat% 69000000010116,prismNat% 69000000010117,prismNat% 69000000010118,prismNat% 69000000010119]
def mass_1_96_120 : Int := Stream.word (prismNat% 69001011096120)
theorem proved_1_96_120 : Run g1 (trace g1 (zeros base)) base cols_1_96_120 mass_1_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_96_120
end
end Thomson.Prism.Route.B1.Side69
