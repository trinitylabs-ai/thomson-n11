import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_264_288 : List Nat := [prismNat% 67000000020264,prismNat% 67000000020265,prismNat% 67000000020266,prismNat% 67000000020267,prismNat% 67000000020268,prismNat% 67000000020269,prismNat% 67000000020270,prismNat% 67000000020271,prismNat% 67000000020272,prismNat% 67000000020273,prismNat% 67000000020274,prismNat% 67000000020275,prismNat% 67000000020276,prismNat% 67000000020277,prismNat% 67000000020278,prismNat% 67000000020279,prismNat% 67000000020280,prismNat% 67000000020281,prismNat% 67000000020282,prismNat% 67000000020283,prismNat% 67000000020284,prismNat% 67000000020285,prismNat% 67000000020286,prismNat% 67000000020287]
def mass_2_264_288 : Int := Stream.word (prismNat% 67001022264288)
theorem proved_2_264_288 : Run g2 (trace g2 (zeros base)) base cols_2_264_288 mass_2_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_264_288
end
end Thomson.Prism.Route.B2.Side67
