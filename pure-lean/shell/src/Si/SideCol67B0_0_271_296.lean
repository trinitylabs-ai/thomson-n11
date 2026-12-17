import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_271_296 : List Nat := [prismNat% 67000000000271,prismNat% 67000000000272,prismNat% 67000000000273,prismNat% 67000000000274,prismNat% 67000000000275,prismNat% 67000000000276,prismNat% 67000000000277,prismNat% 67000000000278,prismNat% 67000000000279,prismNat% 67000000000280,prismNat% 67000000000281,prismNat% 67000000000282,prismNat% 67000000000283,prismNat% 67000000000284,prismNat% 67000000000285,prismNat% 67000000000286,prismNat% 67000000000287,prismNat% 67000000000288,prismNat% 67000000000289,prismNat% 67000000000290,prismNat% 67000000000291,prismNat% 67000000000292,prismNat% 67000000000293,prismNat% 67000000000294,prismNat% 67000000000295]
def mass_0_271_296 : Int := Stream.word (prismNat% 67001000271296)
theorem proved_0_271_296 : Run g0 (trace g0 (zeros base)) base cols_0_271_296 mass_0_271_296 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_271_296
end
end Thomson.Prism.Route.B0.Side67
