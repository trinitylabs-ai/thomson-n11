import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_72_96 : List Nat := [prismNat% 64000000010072,prismNat% 64000000010073,prismNat% 64000000010074,prismNat% 64000000010075,prismNat% 64000000010076,prismNat% 64000000010077,prismNat% 64000000010078,prismNat% 64000000010079,prismNat% 64000000010080,prismNat% 64000000010081,prismNat% 64000000010082,prismNat% 64000000010083,prismNat% 64000000010084,prismNat% 64000000010085,prismNat% 64000000010086,prismNat% 64000000010087,prismNat% 64000000010088,prismNat% 64000000010089,prismNat% 64000000010090,prismNat% 64000000010091,prismNat% 64000000010092,prismNat% 64000000010093,prismNat% 64000000010094,prismNat% 64000000010095]
def mass_0_72_96 : Int := Stream.word (prismNat% 64001010072096)
theorem proved_0_72_96 : Run g0 (trace g0 (zeros base)) base cols_0_72_96 mass_0_72_96 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_72_96
end
end Thomson.Prism.Route.B1.Side64
