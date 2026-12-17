import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_240_264 : List Nat := [prismNat% 73000000020240,prismNat% 73000000020241,prismNat% 73000000020242,prismNat% 73000000020243,prismNat% 73000000020244,prismNat% 73000000020245,prismNat% 73000000020246,prismNat% 73000000020247,prismNat% 73000000020248,prismNat% 73000000020249,prismNat% 73000000020250,prismNat% 73000000020251,prismNat% 73000000020252,prismNat% 73000000020253,prismNat% 73000000020254,prismNat% 73000000020255,prismNat% 73000000020256,prismNat% 73000000020257,prismNat% 73000000020258,prismNat% 73000000020259,prismNat% 73000000020260,prismNat% 73000000020261,prismNat% 73000000020262,prismNat% 73000000020263]
def mass_2_240_264 : Int := Stream.word (prismNat% 73001022240264)
theorem proved_2_240_264 : Run g2 (trace g2 (zeros base)) base cols_2_240_264 mass_2_240_264 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_240_264
end
end Thomson.Prism.Route.B2.Side73
