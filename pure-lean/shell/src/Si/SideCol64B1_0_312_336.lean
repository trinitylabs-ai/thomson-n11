import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_312_336 : List Nat := [prismNat% 64000000010312,prismNat% 64000000010313,prismNat% 64000000010314,prismNat% 64000000010315,prismNat% 64000000010316,prismNat% 64000000010317,prismNat% 64000000010318,prismNat% 64000000010319,prismNat% 64000000010320,prismNat% 64000000010321,prismNat% 64000000010322,prismNat% 64000000010323,prismNat% 64000000010324,prismNat% 64000000010325,prismNat% 64000000010326,prismNat% 64000000010327,prismNat% 64000000010328,prismNat% 64000000010329,prismNat% 64000000010330,prismNat% 64000000010331,prismNat% 64000000010332,prismNat% 64000000010333,prismNat% 64000000010334,prismNat% 64000000010335]
def mass_0_312_336 : Int := Stream.word (prismNat% 64001010312336)
theorem proved_0_312_336 : Run g0 (trace g0 (zeros base)) base cols_0_312_336 mass_0_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_312_336
end
end Thomson.Prism.Route.B1.Side64
