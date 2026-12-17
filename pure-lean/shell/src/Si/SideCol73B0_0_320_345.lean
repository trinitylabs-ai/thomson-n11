import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_320_345 : List Nat := [prismNat% 73000000000320,prismNat% 73000000000321,prismNat% 73000000000322,prismNat% 73000000000323,prismNat% 73000000000324,prismNat% 73000000000325,prismNat% 73000000000326,prismNat% 73000000000327,prismNat% 73000000000328,prismNat% 73000000000329,prismNat% 73000000000330,prismNat% 73000000000331,prismNat% 73000000000332,prismNat% 73000000000333,prismNat% 73000000000334,prismNat% 73000000000335,prismNat% 73000000000336,prismNat% 73000000000337,prismNat% 73000000000338,prismNat% 73000000000339,prismNat% 73000000000340,prismNat% 73000000000341,prismNat% 73000000000342,prismNat% 73000000000343,prismNat% 73000000000344]
def mass_0_320_345 : Int := Stream.word (prismNat% 73001000320345)
theorem proved_0_320_345 : Run g0 (trace g0 (zeros base)) base cols_0_320_345 mass_0_320_345 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_320_345
end
end Thomson.Prism.Route.B0.Side73
