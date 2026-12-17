import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_271_296 : List Nat := [prismNat% 48000000000271,prismNat% 48000000000272,prismNat% 48000000000273,prismNat% 48000000000274,prismNat% 48000000000275,prismNat% 48000000000276,prismNat% 48000000000277,prismNat% 48000000000278,prismNat% 48000000000279,prismNat% 48000000000280,prismNat% 48000000000281,prismNat% 48000000000282,prismNat% 48000000000283,prismNat% 48000000000284,prismNat% 48000000000285,prismNat% 48000000000286,prismNat% 48000000000287,prismNat% 48000000000288,prismNat% 48000000000289,prismNat% 48000000000290,prismNat% 48000000000291,prismNat% 48000000000292,prismNat% 48000000000293,prismNat% 48000000000294,prismNat% 48000000000295]
def mass_1_271_296 : Int := Stream.word (prismNat% 48001001271296)
theorem proved_1_271_296 : Run g1 (trace g1 (zeros base)) base cols_1_271_296 mass_1_271_296 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_271_296
end
end Thomson.Prism.Route.B0.Side48
