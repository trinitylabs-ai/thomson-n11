import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_120_144 : List Nat := [prismNat% 64000000010120,prismNat% 64000000010121,prismNat% 64000000010122,prismNat% 64000000010123,prismNat% 64000000010124,prismNat% 64000000010125,prismNat% 64000000010126,prismNat% 64000000010127,prismNat% 64000000010128,prismNat% 64000000010129,prismNat% 64000000010130,prismNat% 64000000010131,prismNat% 64000000010132,prismNat% 64000000010133,prismNat% 64000000010134,prismNat% 64000000010135,prismNat% 64000000010136,prismNat% 64000000010137,prismNat% 64000000010138,prismNat% 64000000010139,prismNat% 64000000010140,prismNat% 64000000010141,prismNat% 64000000010142,prismNat% 64000000010143]
def mass_1_120_144 : Int := Stream.word (prismNat% 64001011120144)
theorem proved_1_120_144 : Run g1 (trace g1 (zeros base)) base cols_1_120_144 mass_1_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_120_144
end
end Thomson.Prism.Route.B1.Side64
