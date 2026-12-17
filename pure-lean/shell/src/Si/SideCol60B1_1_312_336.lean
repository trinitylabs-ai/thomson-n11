import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_312_336 : List Nat := [prismNat% 60000000010312,prismNat% 60000000010313,prismNat% 60000000010314,prismNat% 60000000010315,prismNat% 60000000010316,prismNat% 60000000010317,prismNat% 60000000010318,prismNat% 60000000010319,prismNat% 60000000010320,prismNat% 60000000010321,prismNat% 60000000010322,prismNat% 60000000010323,prismNat% 60000000010324,prismNat% 60000000010325,prismNat% 60000000010326,prismNat% 60000000010327,prismNat% 60000000010328,prismNat% 60000000010329,prismNat% 60000000010330,prismNat% 60000000010331,prismNat% 60000000010332,prismNat% 60000000010333,prismNat% 60000000010334,prismNat% 60000000010335]
def mass_1_312_336 : Int := Stream.word (prismNat% 60001011312336)
theorem proved_1_312_336 : Run g1 (trace g1 (zeros base)) base cols_1_312_336 mass_1_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_312_336
end
end Thomson.Prism.Route.B1.Side60
