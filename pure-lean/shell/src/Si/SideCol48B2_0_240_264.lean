import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_240_264 : List Nat := [prismNat% 48000000020240,prismNat% 48000000020241,prismNat% 48000000020242,prismNat% 48000000020243,prismNat% 48000000020244,prismNat% 48000000020245,prismNat% 48000000020246,prismNat% 48000000020247,prismNat% 48000000020248,prismNat% 48000000020249,prismNat% 48000000020250,prismNat% 48000000020251,prismNat% 48000000020252,prismNat% 48000000020253,prismNat% 48000000020254,prismNat% 48000000020255,prismNat% 48000000020256,prismNat% 48000000020257,prismNat% 48000000020258,prismNat% 48000000020259,prismNat% 48000000020260,prismNat% 48000000020261,prismNat% 48000000020262,prismNat% 48000000020263]
def mass_0_240_264 : Int := Stream.word (prismNat% 48001020240264)
theorem proved_0_240_264 : Run g0 (trace g0 (zeros base)) base cols_0_240_264 mass_0_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_240_264
end
end Thomson.Prism.Route.B2.Side48
