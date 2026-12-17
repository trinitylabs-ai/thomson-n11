import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_246_271 : List Nat := [prismNat% 64000000000246,prismNat% 64000000000247,prismNat% 64000000000248,prismNat% 64000000000249,prismNat% 64000000000250,prismNat% 64000000000251,prismNat% 64000000000252,prismNat% 64000000000253,prismNat% 64000000000254,prismNat% 64000000000255,prismNat% 64000000000256,prismNat% 64000000000257,prismNat% 64000000000258,prismNat% 64000000000259,prismNat% 64000000000260,prismNat% 64000000000261,prismNat% 64000000000262,prismNat% 64000000000263,prismNat% 64000000000264,prismNat% 64000000000265,prismNat% 64000000000266,prismNat% 64000000000267,prismNat% 64000000000268,prismNat% 64000000000269,prismNat% 64000000000270]
def mass_1_246_271 : Int := Stream.word (prismNat% 64001001246271)
theorem proved_1_246_271 : Run g1 (trace g1 (zeros base)) base cols_1_246_271 mass_1_246_271 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_246_271
end
end Thomson.Prism.Route.B0.Side64
