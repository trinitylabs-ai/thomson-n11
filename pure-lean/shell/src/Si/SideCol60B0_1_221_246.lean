import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_221_246 : List Nat := [prismNat% 60000000000221,prismNat% 60000000000222,prismNat% 60000000000223,prismNat% 60000000000224,prismNat% 60000000000225,prismNat% 60000000000226,prismNat% 60000000000227,prismNat% 60000000000228,prismNat% 60000000000229,prismNat% 60000000000230,prismNat% 60000000000231,prismNat% 60000000000232,prismNat% 60000000000233,prismNat% 60000000000234,prismNat% 60000000000235,prismNat% 60000000000236,prismNat% 60000000000237,prismNat% 60000000000238,prismNat% 60000000000239,prismNat% 60000000000240,prismNat% 60000000000241,prismNat% 60000000000242,prismNat% 60000000000243,prismNat% 60000000000244,prismNat% 60000000000245]
def mass_1_221_246 : Int := Stream.word (prismNat% 60001001221246)
theorem proved_1_221_246 : Run g1 (trace g1 (zeros base)) base cols_1_221_246 mass_1_221_246 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_221_246
end
end Thomson.Prism.Route.B0.Side60
