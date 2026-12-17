import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_360_385 : List Nat := [prismNat% 60000000020360,prismNat% 60000000020361,prismNat% 60000000020362,prismNat% 60000000020363,prismNat% 60000000020364,prismNat% 60000000020365,prismNat% 60000000020366,prismNat% 60000000020367,prismNat% 60000000020368,prismNat% 60000000020369,prismNat% 60000000020370,prismNat% 60000000020371,prismNat% 60000000020372,prismNat% 60000000020373,prismNat% 60000000020374,prismNat% 60000000020375,prismNat% 60000000020376,prismNat% 60000000020377,prismNat% 60000000020378,prismNat% 60000000020379,prismNat% 60000000020380,prismNat% 60000000020381,prismNat% 60000000020382,prismNat% 60000000020383,prismNat% 60000000020384]
def mass_1_360_385 : Int := Stream.word (prismNat% 60001021360385)
theorem proved_1_360_385 : Run g1 (trace g1 (zeros base)) base cols_1_360_385 mass_1_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_360_385
end
end Thomson.Prism.Route.B2.Side60
