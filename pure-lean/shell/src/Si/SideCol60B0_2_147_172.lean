import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_147_172 : List Nat := [prismNat% 60000000000147,prismNat% 60000000000148,prismNat% 60000000000149,prismNat% 60000000000150,prismNat% 60000000000151,prismNat% 60000000000152,prismNat% 60000000000153,prismNat% 60000000000154,prismNat% 60000000000155,prismNat% 60000000000156,prismNat% 60000000000157,prismNat% 60000000000158,prismNat% 60000000000159,prismNat% 60000000000160,prismNat% 60000000000161,prismNat% 60000000000162,prismNat% 60000000000163,prismNat% 60000000000164,prismNat% 60000000000165,prismNat% 60000000000166,prismNat% 60000000000167,prismNat% 60000000000168,prismNat% 60000000000169,prismNat% 60000000000170,prismNat% 60000000000171]
def mass_2_147_172 : Int := Stream.word (prismNat% 60001002147172)
theorem proved_2_147_172 : Run g2 (trace g2 (zeros base)) base cols_2_147_172 mass_2_147_172 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_147_172
end
end Thomson.Prism.Route.B0.Side60
