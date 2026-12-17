import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_312_336 : List Nat := [prismNat% 42000000020312,prismNat% 42000000020313,prismNat% 42000000020314,prismNat% 42000000020315,prismNat% 42000000020316,prismNat% 42000000020317,prismNat% 42000000020318,prismNat% 42000000020319,prismNat% 42000000020320,prismNat% 42000000020321,prismNat% 42000000020322,prismNat% 42000000020323,prismNat% 42000000020324,prismNat% 42000000020325,prismNat% 42000000020326,prismNat% 42000000020327,prismNat% 42000000020328,prismNat% 42000000020329,prismNat% 42000000020330,prismNat% 42000000020331,prismNat% 42000000020332,prismNat% 42000000020333,prismNat% 42000000020334,prismNat% 42000000020335]
def mass_0_312_336 : Int := Stream.word (prismNat% 42001020312336)
theorem proved_0_312_336 : Run g0 (trace g0 (zeros base)) base cols_0_312_336 mass_0_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_312_336
end
end Thomson.Prism.Route.B2.Side42
