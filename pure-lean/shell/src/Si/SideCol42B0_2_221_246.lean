import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_221_246 : List Nat := [prismNat% 42000000000221,prismNat% 42000000000222,prismNat% 42000000000223,prismNat% 42000000000224,prismNat% 42000000000225,prismNat% 42000000000226,prismNat% 42000000000227,prismNat% 42000000000228,prismNat% 42000000000229,prismNat% 42000000000230,prismNat% 42000000000231,prismNat% 42000000000232,prismNat% 42000000000233,prismNat% 42000000000234,prismNat% 42000000000235,prismNat% 42000000000236,prismNat% 42000000000237,prismNat% 42000000000238,prismNat% 42000000000239,prismNat% 42000000000240,prismNat% 42000000000241,prismNat% 42000000000242,prismNat% 42000000000243,prismNat% 42000000000244,prismNat% 42000000000245]
def mass_2_221_246 : Int := Stream.word (prismNat% 42001002221246)
theorem proved_2_221_246 : Run g2 (trace g2 (zeros base)) base cols_2_221_246 mass_2_221_246 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_221_246
end
end Thomson.Prism.Route.B0.Side42
