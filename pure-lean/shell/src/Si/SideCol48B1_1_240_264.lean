import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_240_264 : List Nat := [prismNat% 48000000010240,prismNat% 48000000010241,prismNat% 48000000010242,prismNat% 48000000010243,prismNat% 48000000010244,prismNat% 48000000010245,prismNat% 48000000010246,prismNat% 48000000010247,prismNat% 48000000010248,prismNat% 48000000010249,prismNat% 48000000010250,prismNat% 48000000010251,prismNat% 48000000010252,prismNat% 48000000010253,prismNat% 48000000010254,prismNat% 48000000010255,prismNat% 48000000010256,prismNat% 48000000010257,prismNat% 48000000010258,prismNat% 48000000010259,prismNat% 48000000010260,prismNat% 48000000010261,prismNat% 48000000010262,prismNat% 48000000010263]
def mass_1_240_264 : Int := Stream.word (prismNat% 48001011240264)
theorem proved_1_240_264 : Run g1 (trace g1 (zeros base)) base cols_1_240_264 mass_1_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_240_264
end
end Thomson.Prism.Route.B1.Side48
