import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_271_296 : List Nat := [prismNat% 64000000000271,prismNat% 64000000000272,prismNat% 64000000000273,prismNat% 64000000000274,prismNat% 64000000000275,prismNat% 64000000000276,prismNat% 64000000000277,prismNat% 64000000000278,prismNat% 64000000000279,prismNat% 64000000000280,prismNat% 64000000000281,prismNat% 64000000000282,prismNat% 64000000000283,prismNat% 64000000000284,prismNat% 64000000000285,prismNat% 64000000000286,prismNat% 64000000000287,prismNat% 64000000000288,prismNat% 64000000000289,prismNat% 64000000000290,prismNat% 64000000000291,prismNat% 64000000000292,prismNat% 64000000000293,prismNat% 64000000000294,prismNat% 64000000000295]
def mass_2_271_296 : Int := Stream.word (prismNat% 64001002271296)
theorem proved_2_271_296 : Run g2 (trace g2 (zeros base)) base cols_2_271_296 mass_2_271_296 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_271_296
end
end Thomson.Prism.Route.B0.Side64
