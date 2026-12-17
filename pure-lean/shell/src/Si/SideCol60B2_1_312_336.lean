import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_312_336 : List Nat := [prismNat% 60000000020312,prismNat% 60000000020313,prismNat% 60000000020314,prismNat% 60000000020315,prismNat% 60000000020316,prismNat% 60000000020317,prismNat% 60000000020318,prismNat% 60000000020319,prismNat% 60000000020320,prismNat% 60000000020321,prismNat% 60000000020322,prismNat% 60000000020323,prismNat% 60000000020324,prismNat% 60000000020325,prismNat% 60000000020326,prismNat% 60000000020327,prismNat% 60000000020328,prismNat% 60000000020329,prismNat% 60000000020330,prismNat% 60000000020331,prismNat% 60000000020332,prismNat% 60000000020333,prismNat% 60000000020334,prismNat% 60000000020335]
def mass_1_312_336 : Int := Stream.word (prismNat% 60001021312336)
theorem proved_1_312_336 : Run g1 (trace g1 (zeros base)) base cols_1_312_336 mass_1_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_312_336
end
end Thomson.Prism.Route.B2.Side60
