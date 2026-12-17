import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_96_120 : List Nat := [prismNat% 48000000010096,prismNat% 48000000010097,prismNat% 48000000010098,prismNat% 48000000010099,prismNat% 48000000010100,prismNat% 48000000010101,prismNat% 48000000010102,prismNat% 48000000010103,prismNat% 48000000010104,prismNat% 48000000010105,prismNat% 48000000010106,prismNat% 48000000010107,prismNat% 48000000010108,prismNat% 48000000010109,prismNat% 48000000010110,prismNat% 48000000010111,prismNat% 48000000010112,prismNat% 48000000010113,prismNat% 48000000010114,prismNat% 48000000010115,prismNat% 48000000010116,prismNat% 48000000010117,prismNat% 48000000010118,prismNat% 48000000010119]
def mass_0_96_120 : Int := Stream.word (prismNat% 48001010096120)
theorem proved_0_96_120 : Run g0 (trace g0 (zeros base)) base cols_0_96_120 mass_0_96_120 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_96_120
end
end Thomson.Prism.Route.B1.Side48
