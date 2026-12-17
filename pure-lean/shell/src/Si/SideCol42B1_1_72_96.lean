import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_72_96 : List Nat := [prismNat% 42000000010072,prismNat% 42000000010073,prismNat% 42000000010074,prismNat% 42000000010075,prismNat% 42000000010076,prismNat% 42000000010077,prismNat% 42000000010078,prismNat% 42000000010079,prismNat% 42000000010080,prismNat% 42000000010081,prismNat% 42000000010082,prismNat% 42000000010083,prismNat% 42000000010084,prismNat% 42000000010085,prismNat% 42000000010086,prismNat% 42000000010087,prismNat% 42000000010088,prismNat% 42000000010089,prismNat% 42000000010090,prismNat% 42000000010091,prismNat% 42000000010092,prismNat% 42000000010093,prismNat% 42000000010094,prismNat% 42000000010095]
def mass_1_72_96 : Int := Stream.word (prismNat% 42001011072096)
theorem proved_1_72_96 : Run g1 (trace g1 (zeros base)) base cols_1_72_96 mass_1_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_72_96
end
end Thomson.Prism.Route.B1.Side42
