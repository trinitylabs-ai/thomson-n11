import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_246_271 : List Nat := [prismNat% 48000000000246,prismNat% 48000000000247,prismNat% 48000000000248,prismNat% 48000000000249,prismNat% 48000000000250,prismNat% 48000000000251,prismNat% 48000000000252,prismNat% 48000000000253,prismNat% 48000000000254,prismNat% 48000000000255,prismNat% 48000000000256,prismNat% 48000000000257,prismNat% 48000000000258,prismNat% 48000000000259,prismNat% 48000000000260,prismNat% 48000000000261,prismNat% 48000000000262,prismNat% 48000000000263,prismNat% 48000000000264,prismNat% 48000000000265,prismNat% 48000000000266,prismNat% 48000000000267,prismNat% 48000000000268,prismNat% 48000000000269,prismNat% 48000000000270]
def mass_2_246_271 : Int := Stream.word (prismNat% 48001002246271)
theorem proved_2_246_271 : Run g2 (trace g2 (zeros base)) base cols_2_246_271 mass_2_246_271 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_246_271
end
end Thomson.Prism.Route.B0.Side48
