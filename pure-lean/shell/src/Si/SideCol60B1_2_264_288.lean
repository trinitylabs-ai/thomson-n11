import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_264_288 : List Nat := [prismNat% 60000000010264,prismNat% 60000000010265,prismNat% 60000000010266,prismNat% 60000000010267,prismNat% 60000000010268,prismNat% 60000000010269,prismNat% 60000000010270,prismNat% 60000000010271,prismNat% 60000000010272,prismNat% 60000000010273,prismNat% 60000000010274,prismNat% 60000000010275,prismNat% 60000000010276,prismNat% 60000000010277,prismNat% 60000000010278,prismNat% 60000000010279,prismNat% 60000000010280,prismNat% 60000000010281,prismNat% 60000000010282,prismNat% 60000000010283,prismNat% 60000000010284,prismNat% 60000000010285,prismNat% 60000000010286,prismNat% 60000000010287]
def mass_2_264_288 : Int := Stream.word (prismNat% 60001012264288)
theorem proved_2_264_288 : Run g2 (trace g2 (zeros base)) base cols_2_264_288 mass_2_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_264_288
end
end Thomson.Prism.Route.B1.Side60
