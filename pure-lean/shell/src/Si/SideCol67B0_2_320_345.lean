import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_320_345 : List Nat := [prismNat% 67000000000320,prismNat% 67000000000321,prismNat% 67000000000322,prismNat% 67000000000323,prismNat% 67000000000324,prismNat% 67000000000325,prismNat% 67000000000326,prismNat% 67000000000327,prismNat% 67000000000328,prismNat% 67000000000329,prismNat% 67000000000330,prismNat% 67000000000331,prismNat% 67000000000332,prismNat% 67000000000333,prismNat% 67000000000334,prismNat% 67000000000335,prismNat% 67000000000336,prismNat% 67000000000337,prismNat% 67000000000338,prismNat% 67000000000339,prismNat% 67000000000340,prismNat% 67000000000341,prismNat% 67000000000342,prismNat% 67000000000343,prismNat% 67000000000344]
def mass_2_320_345 : Int := Stream.word (prismNat% 67001002320345)
theorem proved_2_320_345 : Run g2 (trace g2 (zeros base)) base cols_2_320_345 mass_2_320_345 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_320_345
end
end Thomson.Prism.Route.B0.Side67
