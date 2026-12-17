import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_221_246 : List Nat := [prismNat% 48000000000221,prismNat% 48000000000222,prismNat% 48000000000223,prismNat% 48000000000224,prismNat% 48000000000225,prismNat% 48000000000226,prismNat% 48000000000227,prismNat% 48000000000228,prismNat% 48000000000229,prismNat% 48000000000230,prismNat% 48000000000231,prismNat% 48000000000232,prismNat% 48000000000233,prismNat% 48000000000234,prismNat% 48000000000235,prismNat% 48000000000236,prismNat% 48000000000237,prismNat% 48000000000238,prismNat% 48000000000239,prismNat% 48000000000240,prismNat% 48000000000241,prismNat% 48000000000242,prismNat% 48000000000243,prismNat% 48000000000244,prismNat% 48000000000245]
def mass_1_221_246 : Int := Stream.word (prismNat% 48001001221246)
theorem proved_1_221_246 : Run g1 (trace g1 (zeros base)) base cols_1_221_246 mass_1_221_246 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_221_246
end
end Thomson.Prism.Route.B0.Side48
