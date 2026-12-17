import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_264 : List Nat := [prismNat% 69000000020240,prismNat% 69000000020241,prismNat% 69000000020242,prismNat% 69000000020243,prismNat% 69000000020244,prismNat% 69000000020245,prismNat% 69000000020246,prismNat% 69000000020247,prismNat% 69000000020248,prismNat% 69000000020249,prismNat% 69000000020250,prismNat% 69000000020251,prismNat% 69000000020252,prismNat% 69000000020253,prismNat% 69000000020254,prismNat% 69000000020255,prismNat% 69000000020256,prismNat% 69000000020257,prismNat% 69000000020258,prismNat% 69000000020259,prismNat% 69000000020260,prismNat% 69000000020261,prismNat% 69000000020262,prismNat% 69000000020263]
def mass_1_240_264 : Int := Stream.word (prismNat% 69001021240264)
theorem proved_1_240_264 : Run g1 (trace g1 (zeros base)) base cols_1_240_264 mass_1_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_240_264
end
end Thomson.Prism.Route.B2.Side69
