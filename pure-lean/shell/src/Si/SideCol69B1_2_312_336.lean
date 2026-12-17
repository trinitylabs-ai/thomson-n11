import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_312_336 : List Nat := [prismNat% 69000000010312,prismNat% 69000000010313,prismNat% 69000000010314,prismNat% 69000000010315,prismNat% 69000000010316,prismNat% 69000000010317,prismNat% 69000000010318,prismNat% 69000000010319,prismNat% 69000000010320,prismNat% 69000000010321,prismNat% 69000000010322,prismNat% 69000000010323,prismNat% 69000000010324,prismNat% 69000000010325,prismNat% 69000000010326,prismNat% 69000000010327,prismNat% 69000000010328,prismNat% 69000000010329,prismNat% 69000000010330,prismNat% 69000000010331,prismNat% 69000000010332,prismNat% 69000000010333,prismNat% 69000000010334,prismNat% 69000000010335]
def mass_2_312_336 : Int := Stream.word (prismNat% 69001012312336)
theorem proved_2_312_336 : Run g2 (trace g2 (zeros base)) base cols_2_312_336 mass_2_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_312_336
end
end Thomson.Prism.Route.B1.Side69
