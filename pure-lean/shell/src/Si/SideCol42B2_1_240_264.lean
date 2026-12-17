import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_264 : List Nat := [prismNat% 42000000020240,prismNat% 42000000020241,prismNat% 42000000020242,prismNat% 42000000020243,prismNat% 42000000020244,prismNat% 42000000020245,prismNat% 42000000020246,prismNat% 42000000020247,prismNat% 42000000020248,prismNat% 42000000020249,prismNat% 42000000020250,prismNat% 42000000020251,prismNat% 42000000020252,prismNat% 42000000020253,prismNat% 42000000020254,prismNat% 42000000020255,prismNat% 42000000020256,prismNat% 42000000020257,prismNat% 42000000020258,prismNat% 42000000020259,prismNat% 42000000020260,prismNat% 42000000020261,prismNat% 42000000020262,prismNat% 42000000020263]
def mass_1_240_264 : Int := Stream.word (prismNat% 42001021240264)
theorem proved_1_240_264 : Run g1 (trace g1 (zeros base)) base cols_1_240_264 mass_1_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_240_264
end
end Thomson.Prism.Route.B2.Side42
