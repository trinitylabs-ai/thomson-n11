import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_73_98 : List Nat := [prismNat% 73000000000073,prismNat% 73000000000074,prismNat% 73000000000075,prismNat% 73000000000076,prismNat% 73000000000077,prismNat% 73000000000078,prismNat% 73000000000079,prismNat% 73000000000080,prismNat% 73000000000081,prismNat% 73000000000082,prismNat% 73000000000083,prismNat% 73000000000084,prismNat% 73000000000085,prismNat% 73000000000086,prismNat% 73000000000087,prismNat% 73000000000088,prismNat% 73000000000089,prismNat% 73000000000090,prismNat% 73000000000091,prismNat% 73000000000092,prismNat% 73000000000093,prismNat% 73000000000094,prismNat% 73000000000095,prismNat% 73000000000096,prismNat% 73000000000097]
def mass_1_73_98 : Int := Stream.word (prismNat% 73001001073098)
theorem proved_1_73_98 : Run g1 (trace g1 (zeros base)) base cols_1_73_98 mass_1_73_98 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_73_98
end
end Thomson.Prism.Route.B0.Side73
