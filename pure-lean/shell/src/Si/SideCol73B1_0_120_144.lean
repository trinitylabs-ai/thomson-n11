import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_120_144 : List Nat := [prismNat% 73000000010120,prismNat% 73000000010121,prismNat% 73000000010122,prismNat% 73000000010123,prismNat% 73000000010124,prismNat% 73000000010125,prismNat% 73000000010126,prismNat% 73000000010127,prismNat% 73000000010128,prismNat% 73000000010129,prismNat% 73000000010130,prismNat% 73000000010131,prismNat% 73000000010132,prismNat% 73000000010133,prismNat% 73000000010134,prismNat% 73000000010135,prismNat% 73000000010136,prismNat% 73000000010137,prismNat% 73000000010138,prismNat% 73000000010139,prismNat% 73000000010140,prismNat% 73000000010141,prismNat% 73000000010142,prismNat% 73000000010143]
def mass_0_120_144 : Int := Stream.word (prismNat% 73001010120144)
theorem proved_0_120_144 : Run g0 (trace g0 (zeros base)) base cols_0_120_144 mass_0_120_144 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_120_144
end
end Thomson.Prism.Route.B1.Side73
