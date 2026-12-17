import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_72_96 : List Nat := [prismNat% 73000000010072,prismNat% 73000000010073,prismNat% 73000000010074,prismNat% 73000000010075,prismNat% 73000000010076,prismNat% 73000000010077,prismNat% 73000000010078,prismNat% 73000000010079,prismNat% 73000000010080,prismNat% 73000000010081,prismNat% 73000000010082,prismNat% 73000000010083,prismNat% 73000000010084,prismNat% 73000000010085,prismNat% 73000000010086,prismNat% 73000000010087,prismNat% 73000000010088,prismNat% 73000000010089,prismNat% 73000000010090,prismNat% 73000000010091,prismNat% 73000000010092,prismNat% 73000000010093,prismNat% 73000000010094,prismNat% 73000000010095]
def mass_1_72_96 : Int := Stream.word (prismNat% 73001011072096)
theorem proved_1_72_96 : Run g1 (trace g1 (zeros base)) base cols_1_72_96 mass_1_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_72_96
end
end Thomson.Prism.Route.B1.Side73
