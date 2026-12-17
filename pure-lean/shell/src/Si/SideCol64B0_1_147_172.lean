import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_147_172 : List Nat := [prismNat% 64000000000147,prismNat% 64000000000148,prismNat% 64000000000149,prismNat% 64000000000150,prismNat% 64000000000151,prismNat% 64000000000152,prismNat% 64000000000153,prismNat% 64000000000154,prismNat% 64000000000155,prismNat% 64000000000156,prismNat% 64000000000157,prismNat% 64000000000158,prismNat% 64000000000159,prismNat% 64000000000160,prismNat% 64000000000161,prismNat% 64000000000162,prismNat% 64000000000163,prismNat% 64000000000164,prismNat% 64000000000165,prismNat% 64000000000166,prismNat% 64000000000167,prismNat% 64000000000168,prismNat% 64000000000169,prismNat% 64000000000170,prismNat% 64000000000171]
def mass_1_147_172 : Int := Stream.word (prismNat% 64001001147172)
theorem proved_1_147_172 : Run g1 (trace g1 (zeros base)) base cols_1_147_172 mass_1_147_172 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_147_172
end
end Thomson.Prism.Route.B0.Side64
