import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_296_320 : List Nat := [prismNat% 67000000000296,prismNat% 67000000000297,prismNat% 67000000000298,prismNat% 67000000000299,prismNat% 67000000000300,prismNat% 67000000000301,prismNat% 67000000000302,prismNat% 67000000000303,prismNat% 67000000000304,prismNat% 67000000000305,prismNat% 67000000000306,prismNat% 67000000000307,prismNat% 67000000000308,prismNat% 67000000000309,prismNat% 67000000000310,prismNat% 67000000000311,prismNat% 67000000000312,prismNat% 67000000000313,prismNat% 67000000000314,prismNat% 67000000000315,prismNat% 67000000000316,prismNat% 67000000000317,prismNat% 67000000000318,prismNat% 67000000000319]
def mass_1_296_320 : Int := Stream.word (prismNat% 67001001296320)
theorem proved_1_296_320 : Run g1 (trace g1 (zeros base)) base cols_1_296_320 mass_1_296_320 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_296_320
end
end Thomson.Prism.Route.B0.Side67
