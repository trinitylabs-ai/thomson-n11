import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_264_288 : List Nat := [prismNat% 73000000020264,prismNat% 73000000020265,prismNat% 73000000020266,prismNat% 73000000020267,prismNat% 73000000020268,prismNat% 73000000020269,prismNat% 73000000020270,prismNat% 73000000020271,prismNat% 73000000020272,prismNat% 73000000020273,prismNat% 73000000020274,prismNat% 73000000020275,prismNat% 73000000020276,prismNat% 73000000020277,prismNat% 73000000020278,prismNat% 73000000020279,prismNat% 73000000020280,prismNat% 73000000020281,prismNat% 73000000020282,prismNat% 73000000020283,prismNat% 73000000020284,prismNat% 73000000020285,prismNat% 73000000020286,prismNat% 73000000020287]
def mass_2_264_288 : Int := Stream.word (prismNat% 73001022264288)
theorem proved_2_264_288 : Run g2 (trace g2 (zeros base)) base cols_2_264_288 mass_2_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_264_288
end
end Thomson.Prism.Route.B2.Side73
