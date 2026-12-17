import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_312_336 : List Nat := [prismNat% 48000000020312,prismNat% 48000000020313,prismNat% 48000000020314,prismNat% 48000000020315,prismNat% 48000000020316,prismNat% 48000000020317,prismNat% 48000000020318,prismNat% 48000000020319,prismNat% 48000000020320,prismNat% 48000000020321,prismNat% 48000000020322,prismNat% 48000000020323,prismNat% 48000000020324,prismNat% 48000000020325,prismNat% 48000000020326,prismNat% 48000000020327,prismNat% 48000000020328,prismNat% 48000000020329,prismNat% 48000000020330,prismNat% 48000000020331,prismNat% 48000000020332,prismNat% 48000000020333,prismNat% 48000000020334,prismNat% 48000000020335]
def mass_2_312_336 : Int := Stream.word (prismNat% 48001022312336)
theorem proved_2_312_336 : Run g2 (trace g2 (zeros base)) base cols_2_312_336 mass_2_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_312_336
end
end Thomson.Prism.Route.B2.Side48
