import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_73_98 : List Nat := [prismNat% 48000000000073,prismNat% 48000000000074,prismNat% 48000000000075,prismNat% 48000000000076,prismNat% 48000000000077,prismNat% 48000000000078,prismNat% 48000000000079,prismNat% 48000000000080,prismNat% 48000000000081,prismNat% 48000000000082,prismNat% 48000000000083,prismNat% 48000000000084,prismNat% 48000000000085,prismNat% 48000000000086,prismNat% 48000000000087,prismNat% 48000000000088,prismNat% 48000000000089,prismNat% 48000000000090,prismNat% 48000000000091,prismNat% 48000000000092,prismNat% 48000000000093,prismNat% 48000000000094,prismNat% 48000000000095,prismNat% 48000000000096,prismNat% 48000000000097]
def mass_1_73_98 : Int := Stream.word (prismNat% 48001001073098)
theorem proved_1_73_98 : Run g1 (trace g1 (zeros base)) base cols_1_73_98 mass_1_73_98 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_73_98
end
end Thomson.Prism.Route.B0.Side48
