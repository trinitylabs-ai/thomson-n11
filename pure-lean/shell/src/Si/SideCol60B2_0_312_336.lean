import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_312_336 : List Nat := [prismNat% 60000000020312,prismNat% 60000000020313,prismNat% 60000000020314,prismNat% 60000000020315,prismNat% 60000000020316,prismNat% 60000000020317,prismNat% 60000000020318,prismNat% 60000000020319,prismNat% 60000000020320,prismNat% 60000000020321,prismNat% 60000000020322,prismNat% 60000000020323,prismNat% 60000000020324,prismNat% 60000000020325,prismNat% 60000000020326,prismNat% 60000000020327,prismNat% 60000000020328,prismNat% 60000000020329,prismNat% 60000000020330,prismNat% 60000000020331,prismNat% 60000000020332,prismNat% 60000000020333,prismNat% 60000000020334,prismNat% 60000000020335]
def mass_0_312_336 : Int := Stream.word (prismNat% 60001020312336)
theorem proved_0_312_336 : Run g0 (trace g0 (zeros base)) base cols_0_312_336 mass_0_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_312_336
end
end Thomson.Prism.Route.B2.Side60
