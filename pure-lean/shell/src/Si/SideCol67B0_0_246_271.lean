import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_246_271 : List Nat := [prismNat% 67000000000246,prismNat% 67000000000247,prismNat% 67000000000248,prismNat% 67000000000249,prismNat% 67000000000250,prismNat% 67000000000251,prismNat% 67000000000252,prismNat% 67000000000253,prismNat% 67000000000254,prismNat% 67000000000255,prismNat% 67000000000256,prismNat% 67000000000257,prismNat% 67000000000258,prismNat% 67000000000259,prismNat% 67000000000260,prismNat% 67000000000261,prismNat% 67000000000262,prismNat% 67000000000263,prismNat% 67000000000264,prismNat% 67000000000265,prismNat% 67000000000266,prismNat% 67000000000267,prismNat% 67000000000268,prismNat% 67000000000269,prismNat% 67000000000270]
def mass_0_246_271 : Int := Stream.word (prismNat% 67001000246271)
theorem proved_0_246_271 : Run g0 (trace g0 (zeros base)) base cols_0_246_271 mass_0_246_271 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_246_271
end
end Thomson.Prism.Route.B0.Side67
