import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_360_385 : List Nat := [prismNat% 42000000020360,prismNat% 42000000020361,prismNat% 42000000020362,prismNat% 42000000020363,prismNat% 42000000020364,prismNat% 42000000020365,prismNat% 42000000020366,prismNat% 42000000020367,prismNat% 42000000020368,prismNat% 42000000020369,prismNat% 42000000020370,prismNat% 42000000020371,prismNat% 42000000020372,prismNat% 42000000020373,prismNat% 42000000020374,prismNat% 42000000020375,prismNat% 42000000020376,prismNat% 42000000020377,prismNat% 42000000020378,prismNat% 42000000020379,prismNat% 42000000020380,prismNat% 42000000020381,prismNat% 42000000020382,prismNat% 42000000020383,prismNat% 42000000020384]
def mass_2_360_385 : Int := Stream.word (prismNat% 42001022360385)
theorem proved_2_360_385 : Run g2 (trace g2 (zeros base)) base cols_2_360_385 mass_2_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_360_385
end
end Thomson.Prism.Route.B2.Side42
