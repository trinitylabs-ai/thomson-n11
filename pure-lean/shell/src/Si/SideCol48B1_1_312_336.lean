import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_312_336 : List Nat := [prismNat% 48000000010312,prismNat% 48000000010313,prismNat% 48000000010314,prismNat% 48000000010315,prismNat% 48000000010316,prismNat% 48000000010317,prismNat% 48000000010318,prismNat% 48000000010319,prismNat% 48000000010320,prismNat% 48000000010321,prismNat% 48000000010322,prismNat% 48000000010323,prismNat% 48000000010324,prismNat% 48000000010325,prismNat% 48000000010326,prismNat% 48000000010327,prismNat% 48000000010328,prismNat% 48000000010329,prismNat% 48000000010330,prismNat% 48000000010331,prismNat% 48000000010332,prismNat% 48000000010333,prismNat% 48000000010334,prismNat% 48000000010335]
def mass_1_312_336 : Int := Stream.word (prismNat% 48001011312336)
theorem proved_1_312_336 : Run g1 (trace g1 (zeros base)) base cols_1_312_336 mass_1_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_312_336
end
end Thomson.Prism.Route.B1.Side48
