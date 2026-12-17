import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_221_246 : List Nat := [prismNat% 67000000000221,prismNat% 67000000000222,prismNat% 67000000000223,prismNat% 67000000000224,prismNat% 67000000000225,prismNat% 67000000000226,prismNat% 67000000000227,prismNat% 67000000000228,prismNat% 67000000000229,prismNat% 67000000000230,prismNat% 67000000000231,prismNat% 67000000000232,prismNat% 67000000000233,prismNat% 67000000000234,prismNat% 67000000000235,prismNat% 67000000000236,prismNat% 67000000000237,prismNat% 67000000000238,prismNat% 67000000000239,prismNat% 67000000000240,prismNat% 67000000000241,prismNat% 67000000000242,prismNat% 67000000000243,prismNat% 67000000000244,prismNat% 67000000000245]
def mass_0_221_246 : Int := Stream.word (prismNat% 67001000221246)
theorem proved_0_221_246 : Run g0 (trace g0 (zeros base)) base cols_0_221_246 mass_0_221_246 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_221_246
end
end Thomson.Prism.Route.B0.Side67
