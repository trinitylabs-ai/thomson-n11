import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_72_96 : List Nat := [prismNat% 60000000010072,prismNat% 60000000010073,prismNat% 60000000010074,prismNat% 60000000010075,prismNat% 60000000010076,prismNat% 60000000010077,prismNat% 60000000010078,prismNat% 60000000010079,prismNat% 60000000010080,prismNat% 60000000010081,prismNat% 60000000010082,prismNat% 60000000010083,prismNat% 60000000010084,prismNat% 60000000010085,prismNat% 60000000010086,prismNat% 60000000010087,prismNat% 60000000010088,prismNat% 60000000010089,prismNat% 60000000010090,prismNat% 60000000010091,prismNat% 60000000010092,prismNat% 60000000010093,prismNat% 60000000010094,prismNat% 60000000010095]
def mass_1_72_96 : Int := Stream.word (prismNat% 60001011072096)
theorem proved_1_72_96 : Run g1 (trace g1 (zeros base)) base cols_1_72_96 mass_1_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_72_96
end
end Thomson.Prism.Route.B1.Side60
