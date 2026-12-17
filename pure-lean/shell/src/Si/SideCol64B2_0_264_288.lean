import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_264_288 : List Nat := [prismNat% 64000000020264,prismNat% 64000000020265,prismNat% 64000000020266,prismNat% 64000000020267,prismNat% 64000000020268,prismNat% 64000000020269,prismNat% 64000000020270,prismNat% 64000000020271,prismNat% 64000000020272,prismNat% 64000000020273,prismNat% 64000000020274,prismNat% 64000000020275,prismNat% 64000000020276,prismNat% 64000000020277,prismNat% 64000000020278,prismNat% 64000000020279,prismNat% 64000000020280,prismNat% 64000000020281,prismNat% 64000000020282,prismNat% 64000000020283,prismNat% 64000000020284,prismNat% 64000000020285,prismNat% 64000000020286,prismNat% 64000000020287]
def mass_0_264_288 : Int := Stream.word (prismNat% 64001020264288)
theorem proved_0_264_288 : Run g0 (trace g0 (zeros base)) base cols_0_264_288 mass_0_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_264_288
end
end Thomson.Prism.Route.B2.Side64
