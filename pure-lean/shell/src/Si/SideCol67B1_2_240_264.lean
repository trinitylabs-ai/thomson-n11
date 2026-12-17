import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_240_264 : List Nat := [prismNat% 67000000010240,prismNat% 67000000010241,prismNat% 67000000010242,prismNat% 67000000010243,prismNat% 67000000010244,prismNat% 67000000010245,prismNat% 67000000010246,prismNat% 67000000010247,prismNat% 67000000010248,prismNat% 67000000010249,prismNat% 67000000010250,prismNat% 67000000010251,prismNat% 67000000010252,prismNat% 67000000010253,prismNat% 67000000010254,prismNat% 67000000010255,prismNat% 67000000010256,prismNat% 67000000010257,prismNat% 67000000010258,prismNat% 67000000010259,prismNat% 67000000010260,prismNat% 67000000010261,prismNat% 67000000010262,prismNat% 67000000010263]
def mass_2_240_264 : Int := Stream.word (prismNat% 67001012240264)
theorem proved_2_240_264 : Run g2 (trace g2 (zeros base)) base cols_2_240_264 mass_2_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_240_264
end
end Thomson.Prism.Route.B1.Side67
