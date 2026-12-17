import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_264 : List Nat := [prismNat% 67000000020240,prismNat% 67000000020241,prismNat% 67000000020242,prismNat% 67000000020243,prismNat% 67000000020244,prismNat% 67000000020245,prismNat% 67000000020246,prismNat% 67000000020247,prismNat% 67000000020248,prismNat% 67000000020249,prismNat% 67000000020250,prismNat% 67000000020251,prismNat% 67000000020252,prismNat% 67000000020253,prismNat% 67000000020254,prismNat% 67000000020255,prismNat% 67000000020256,prismNat% 67000000020257,prismNat% 67000000020258,prismNat% 67000000020259,prismNat% 67000000020260,prismNat% 67000000020261,prismNat% 67000000020262,prismNat% 67000000020263]
def mass_1_240_264 : Int := Stream.word (prismNat% 67001021240264)
theorem proved_1_240_264 : Run g1 (trace g1 (zeros base)) base cols_1_240_264 mass_1_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_240_264
end
end Thomson.Prism.Route.B2.Side67
