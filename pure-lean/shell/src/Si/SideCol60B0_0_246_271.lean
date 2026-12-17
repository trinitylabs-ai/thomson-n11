import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_246_271 : List Nat := [prismNat% 60000000000246,prismNat% 60000000000247,prismNat% 60000000000248,prismNat% 60000000000249,prismNat% 60000000000250,prismNat% 60000000000251,prismNat% 60000000000252,prismNat% 60000000000253,prismNat% 60000000000254,prismNat% 60000000000255,prismNat% 60000000000256,prismNat% 60000000000257,prismNat% 60000000000258,prismNat% 60000000000259,prismNat% 60000000000260,prismNat% 60000000000261,prismNat% 60000000000262,prismNat% 60000000000263,prismNat% 60000000000264,prismNat% 60000000000265,prismNat% 60000000000266,prismNat% 60000000000267,prismNat% 60000000000268,prismNat% 60000000000269,prismNat% 60000000000270]
def mass_0_246_271 : Int := Stream.word (prismNat% 60001000246271)
theorem proved_0_246_271 : Run g0 (trace g0 (zeros base)) base cols_0_246_271 mass_0_246_271 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_246_271
end
end Thomson.Prism.Route.B0.Side60
