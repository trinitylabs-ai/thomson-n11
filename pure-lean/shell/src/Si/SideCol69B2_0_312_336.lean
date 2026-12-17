import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_312_336 : List Nat := [prismNat% 69000000020312,prismNat% 69000000020313,prismNat% 69000000020314,prismNat% 69000000020315,prismNat% 69000000020316,prismNat% 69000000020317,prismNat% 69000000020318,prismNat% 69000000020319,prismNat% 69000000020320,prismNat% 69000000020321,prismNat% 69000000020322,prismNat% 69000000020323,prismNat% 69000000020324,prismNat% 69000000020325,prismNat% 69000000020326,prismNat% 69000000020327,prismNat% 69000000020328,prismNat% 69000000020329,prismNat% 69000000020330,prismNat% 69000000020331,prismNat% 69000000020332,prismNat% 69000000020333,prismNat% 69000000020334,prismNat% 69000000020335]
def mass_0_312_336 : Int := Stream.word (prismNat% 69001020312336)
theorem proved_0_312_336 : Run g0 (trace g0 (zeros base)) base cols_0_312_336 mass_0_312_336 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_312_336
end
end Thomson.Prism.Route.B2.Side69
