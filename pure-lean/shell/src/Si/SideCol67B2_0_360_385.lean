import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_360_385 : List Nat := [prismNat% 67000000020360,prismNat% 67000000020361,prismNat% 67000000020362,prismNat% 67000000020363,prismNat% 67000000020364,prismNat% 67000000020365,prismNat% 67000000020366,prismNat% 67000000020367,prismNat% 67000000020368,prismNat% 67000000020369,prismNat% 67000000020370,prismNat% 67000000020371,prismNat% 67000000020372,prismNat% 67000000020373,prismNat% 67000000020374,prismNat% 67000000020375,prismNat% 67000000020376,prismNat% 67000000020377,prismNat% 67000000020378,prismNat% 67000000020379,prismNat% 67000000020380,prismNat% 67000000020381,prismNat% 67000000020382,prismNat% 67000000020383,prismNat% 67000000020384]
def mass_0_360_385 : Int := Stream.word (prismNat% 67001020360385)
theorem proved_0_360_385 : Run g0 (trace g0 (zeros base)) base cols_0_360_385 mass_0_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_360_385
end
end Thomson.Prism.Route.B2.Side67
