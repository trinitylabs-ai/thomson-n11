import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_320_345 : List Nat := [prismNat% 42000000000320,prismNat% 42000000000321,prismNat% 42000000000322,prismNat% 42000000000323,prismNat% 42000000000324,prismNat% 42000000000325,prismNat% 42000000000326,prismNat% 42000000000327,prismNat% 42000000000328,prismNat% 42000000000329,prismNat% 42000000000330,prismNat% 42000000000331,prismNat% 42000000000332,prismNat% 42000000000333,prismNat% 42000000000334,prismNat% 42000000000335,prismNat% 42000000000336,prismNat% 42000000000337,prismNat% 42000000000338,prismNat% 42000000000339,prismNat% 42000000000340,prismNat% 42000000000341,prismNat% 42000000000342,prismNat% 42000000000343,prismNat% 42000000000344]
def mass_0_320_345 : Int := Stream.word (prismNat% 42001000320345)
theorem proved_0_320_345 : Run g0 (trace g0 (zeros base)) base cols_0_320_345 mass_0_320_345 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_320_345
end
end Thomson.Prism.Route.B0.Side42
