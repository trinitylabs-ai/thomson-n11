import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_96_120 : List Nat := [prismNat% 64000000010096,prismNat% 64000000010097,prismNat% 64000000010098,prismNat% 64000000010099,prismNat% 64000000010100,prismNat% 64000000010101,prismNat% 64000000010102,prismNat% 64000000010103,prismNat% 64000000010104,prismNat% 64000000010105,prismNat% 64000000010106,prismNat% 64000000010107,prismNat% 64000000010108,prismNat% 64000000010109,prismNat% 64000000010110,prismNat% 64000000010111,prismNat% 64000000010112,prismNat% 64000000010113,prismNat% 64000000010114,prismNat% 64000000010115,prismNat% 64000000010116,prismNat% 64000000010117,prismNat% 64000000010118,prismNat% 64000000010119]
def mass_1_96_120 : Int := Stream.word (prismNat% 64001011096120)
theorem proved_1_96_120 : Run g1 (trace g1 (zeros base)) base cols_1_96_120 mass_1_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_96_120
end
end Thomson.Prism.Route.B1.Side64
