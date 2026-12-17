import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_271_296 : List Nat := [prismNat% 42000000000271,prismNat% 42000000000272,prismNat% 42000000000273,prismNat% 42000000000274,prismNat% 42000000000275,prismNat% 42000000000276,prismNat% 42000000000277,prismNat% 42000000000278,prismNat% 42000000000279,prismNat% 42000000000280,prismNat% 42000000000281,prismNat% 42000000000282,prismNat% 42000000000283,prismNat% 42000000000284,prismNat% 42000000000285,prismNat% 42000000000286,prismNat% 42000000000287,prismNat% 42000000000288,prismNat% 42000000000289,prismNat% 42000000000290,prismNat% 42000000000291,prismNat% 42000000000292,prismNat% 42000000000293,prismNat% 42000000000294,prismNat% 42000000000295]
def mass_1_271_296 : Int := Stream.word (prismNat% 42001001271296)
theorem proved_1_271_296 : Run g1 (trace g1 (zeros base)) base cols_1_271_296 mass_1_271_296 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_271_296
end
end Thomson.Prism.Route.B0.Side42
