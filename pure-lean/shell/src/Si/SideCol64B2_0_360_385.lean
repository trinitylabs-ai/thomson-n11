import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_360_385 : List Nat := [prismNat% 64000000020360,prismNat% 64000000020361,prismNat% 64000000020362,prismNat% 64000000020363,prismNat% 64000000020364,prismNat% 64000000020365,prismNat% 64000000020366,prismNat% 64000000020367,prismNat% 64000000020368,prismNat% 64000000020369,prismNat% 64000000020370,prismNat% 64000000020371,prismNat% 64000000020372,prismNat% 64000000020373,prismNat% 64000000020374,prismNat% 64000000020375,prismNat% 64000000020376,prismNat% 64000000020377,prismNat% 64000000020378,prismNat% 64000000020379,prismNat% 64000000020380,prismNat% 64000000020381,prismNat% 64000000020382,prismNat% 64000000020383,prismNat% 64000000020384]
def mass_0_360_385 : Int := Stream.word (prismNat% 64001020360385)
theorem proved_0_360_385 : Run g0 (trace g0 (zeros base)) base cols_0_360_385 mass_0_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_360_385
end
end Thomson.Prism.Route.B2.Side64
