import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_120_144 : List Nat := [prismNat% 48000000010120,prismNat% 48000000010121,prismNat% 48000000010122,prismNat% 48000000010123,prismNat% 48000000010124,prismNat% 48000000010125,prismNat% 48000000010126,prismNat% 48000000010127,prismNat% 48000000010128,prismNat% 48000000010129,prismNat% 48000000010130,prismNat% 48000000010131,prismNat% 48000000010132,prismNat% 48000000010133,prismNat% 48000000010134,prismNat% 48000000010135,prismNat% 48000000010136,prismNat% 48000000010137,prismNat% 48000000010138,prismNat% 48000000010139,prismNat% 48000000010140,prismNat% 48000000010141,prismNat% 48000000010142,prismNat% 48000000010143]
def mass_2_120_144 : Int := Stream.word (prismNat% 48001012120144)
theorem proved_2_120_144 : Run g2 (trace g2 (zeros base)) base cols_2_120_144 mass_2_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_120_144
end
end Thomson.Prism.Route.B1.Side48
