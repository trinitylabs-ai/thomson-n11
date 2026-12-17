import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_312_336 : List Nat := [prismNat% 73000000010312,prismNat% 73000000010313,prismNat% 73000000010314,prismNat% 73000000010315,prismNat% 73000000010316,prismNat% 73000000010317,prismNat% 73000000010318,prismNat% 73000000010319,prismNat% 73000000010320,prismNat% 73000000010321,prismNat% 73000000010322,prismNat% 73000000010323,prismNat% 73000000010324,prismNat% 73000000010325,prismNat% 73000000010326,prismNat% 73000000010327,prismNat% 73000000010328,prismNat% 73000000010329,prismNat% 73000000010330,prismNat% 73000000010331,prismNat% 73000000010332,prismNat% 73000000010333,prismNat% 73000000010334,prismNat% 73000000010335]
def mass_2_312_336 : Int := Stream.word (prismNat% 73001012312336)
theorem proved_2_312_336 : Run g2 (trace g2 (zeros base)) base cols_2_312_336 mass_2_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_312_336
end
end Thomson.Prism.Route.B1.Side73
