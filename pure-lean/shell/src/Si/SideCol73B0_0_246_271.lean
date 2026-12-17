import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_246_271 : List Nat := [prismNat% 73000000000246,prismNat% 73000000000247,prismNat% 73000000000248,prismNat% 73000000000249,prismNat% 73000000000250,prismNat% 73000000000251,prismNat% 73000000000252,prismNat% 73000000000253,prismNat% 73000000000254,prismNat% 73000000000255,prismNat% 73000000000256,prismNat% 73000000000257,prismNat% 73000000000258,prismNat% 73000000000259,prismNat% 73000000000260,prismNat% 73000000000261,prismNat% 73000000000262,prismNat% 73000000000263,prismNat% 73000000000264,prismNat% 73000000000265,prismNat% 73000000000266,prismNat% 73000000000267,prismNat% 73000000000268,prismNat% 73000000000269,prismNat% 73000000000270]
def mass_0_246_271 : Int := Stream.word (prismNat% 73001000246271)
theorem proved_0_246_271 : Run g0 (trace g0 (zeros base)) base cols_0_246_271 mass_0_246_271 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_246_271
end
end Thomson.Prism.Route.B0.Side73
