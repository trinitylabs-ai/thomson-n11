import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_147_172 : List Nat := [prismNat% 42000000000147,prismNat% 42000000000148,prismNat% 42000000000149,prismNat% 42000000000150,prismNat% 42000000000151,prismNat% 42000000000152,prismNat% 42000000000153,prismNat% 42000000000154,prismNat% 42000000000155,prismNat% 42000000000156,prismNat% 42000000000157,prismNat% 42000000000158,prismNat% 42000000000159,prismNat% 42000000000160,prismNat% 42000000000161,prismNat% 42000000000162,prismNat% 42000000000163,prismNat% 42000000000164,prismNat% 42000000000165,prismNat% 42000000000166,prismNat% 42000000000167,prismNat% 42000000000168,prismNat% 42000000000169,prismNat% 42000000000170,prismNat% 42000000000171]
def mass_0_147_172 : Int := Stream.word (prismNat% 42001000147172)
theorem proved_0_147_172 : Run g0 (trace g0 (zeros base)) base cols_0_147_172 mass_0_147_172 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_147_172
end
end Thomson.Prism.Route.B0.Side42
