import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_264 : List Nat := [prismNat% 60000000020240,prismNat% 60000000020241,prismNat% 60000000020242,prismNat% 60000000020243,prismNat% 60000000020244,prismNat% 60000000020245,prismNat% 60000000020246,prismNat% 60000000020247,prismNat% 60000000020248,prismNat% 60000000020249,prismNat% 60000000020250,prismNat% 60000000020251,prismNat% 60000000020252,prismNat% 60000000020253,prismNat% 60000000020254,prismNat% 60000000020255,prismNat% 60000000020256,prismNat% 60000000020257,prismNat% 60000000020258,prismNat% 60000000020259,prismNat% 60000000020260,prismNat% 60000000020261,prismNat% 60000000020262,prismNat% 60000000020263]
def mass_1_240_264 : Int := Stream.word (prismNat% 60001021240264)
theorem proved_1_240_264 : Run g1 (trace g1 (zeros base)) base cols_1_240_264 mass_1_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_240_264
end
end Thomson.Prism.Route.B2.Side60
