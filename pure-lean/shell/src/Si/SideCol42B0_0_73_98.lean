import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_73_98 : List Nat := [prismNat% 42000000000073,prismNat% 42000000000074,prismNat% 42000000000075,prismNat% 42000000000076,prismNat% 42000000000077,prismNat% 42000000000078,prismNat% 42000000000079,prismNat% 42000000000080,prismNat% 42000000000081,prismNat% 42000000000082,prismNat% 42000000000083,prismNat% 42000000000084,prismNat% 42000000000085,prismNat% 42000000000086,prismNat% 42000000000087,prismNat% 42000000000088,prismNat% 42000000000089,prismNat% 42000000000090,prismNat% 42000000000091,prismNat% 42000000000092,prismNat% 42000000000093,prismNat% 42000000000094,prismNat% 42000000000095,prismNat% 42000000000096,prismNat% 42000000000097]
def mass_0_73_98 : Int := Stream.word (prismNat% 42001000073098)
theorem proved_0_73_98 : Run g0 (trace g0 (zeros base)) base cols_0_73_98 mass_0_73_98 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_73_98
end
end Thomson.Prism.Route.B0.Side42
