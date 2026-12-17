import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_72_96 : List Nat := [prismNat% 67000000010072,prismNat% 67000000010073,prismNat% 67000000010074,prismNat% 67000000010075,prismNat% 67000000010076,prismNat% 67000000010077,prismNat% 67000000010078,prismNat% 67000000010079,prismNat% 67000000010080,prismNat% 67000000010081,prismNat% 67000000010082,prismNat% 67000000010083,prismNat% 67000000010084,prismNat% 67000000010085,prismNat% 67000000010086,prismNat% 67000000010087,prismNat% 67000000010088,prismNat% 67000000010089,prismNat% 67000000010090,prismNat% 67000000010091,prismNat% 67000000010092,prismNat% 67000000010093,prismNat% 67000000010094,prismNat% 67000000010095]
def mass_1_72_96 : Int := Stream.word (prismNat% 67001011072096)
theorem proved_1_72_96 : Run g1 (trace g1 (zeros base)) base cols_1_72_96 mass_1_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_72_96
end
end Thomson.Prism.Route.B1.Side67
