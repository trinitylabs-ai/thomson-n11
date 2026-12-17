import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_72_96 : List Nat := [prismNat% 73000000020072,prismNat% 73000000020073,prismNat% 73000000020074,prismNat% 73000000020075,prismNat% 73000000020076,prismNat% 73000000020077,prismNat% 73000000020078,prismNat% 73000000020079,prismNat% 73000000020080,prismNat% 73000000020081,prismNat% 73000000020082,prismNat% 73000000020083,prismNat% 73000000020084,prismNat% 73000000020085,prismNat% 73000000020086,prismNat% 73000000020087,prismNat% 73000000020088,prismNat% 73000000020089,prismNat% 73000000020090,prismNat% 73000000020091,prismNat% 73000000020092,prismNat% 73000000020093,prismNat% 73000000020094,prismNat% 73000000020095]
def mass_0_72_96 : Int := Stream.word (prismNat% 73001020072096)
theorem proved_0_72_96 : Run g0 (trace g0 (zeros base)) base cols_0_72_96 mass_0_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_72_96
end
end Thomson.Prism.Route.B2.Side73
