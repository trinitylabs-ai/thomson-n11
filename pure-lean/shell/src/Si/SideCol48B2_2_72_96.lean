import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_72_96 : List Nat := [prismNat% 48000000020072,prismNat% 48000000020073,prismNat% 48000000020074,prismNat% 48000000020075,prismNat% 48000000020076,prismNat% 48000000020077,prismNat% 48000000020078,prismNat% 48000000020079,prismNat% 48000000020080,prismNat% 48000000020081,prismNat% 48000000020082,prismNat% 48000000020083,prismNat% 48000000020084,prismNat% 48000000020085,prismNat% 48000000020086,prismNat% 48000000020087,prismNat% 48000000020088,prismNat% 48000000020089,prismNat% 48000000020090,prismNat% 48000000020091,prismNat% 48000000020092,prismNat% 48000000020093,prismNat% 48000000020094,prismNat% 48000000020095]
def mass_2_72_96 : Int := Stream.word (prismNat% 48001022072096)
theorem proved_2_72_96 : Run g2 (trace g2 (zeros base)) base cols_2_72_96 mass_2_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_72_96
end
end Thomson.Prism.Route.B2.Side48
