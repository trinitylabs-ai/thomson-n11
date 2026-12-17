import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_264_288 : List Nat := [prismNat% 67000000010264,prismNat% 67000000010265,prismNat% 67000000010266,prismNat% 67000000010267,prismNat% 67000000010268,prismNat% 67000000010269,prismNat% 67000000010270,prismNat% 67000000010271,prismNat% 67000000010272,prismNat% 67000000010273,prismNat% 67000000010274,prismNat% 67000000010275,prismNat% 67000000010276,prismNat% 67000000010277,prismNat% 67000000010278,prismNat% 67000000010279,prismNat% 67000000010280,prismNat% 67000000010281,prismNat% 67000000010282,prismNat% 67000000010283,prismNat% 67000000010284,prismNat% 67000000010285,prismNat% 67000000010286,prismNat% 67000000010287]
def mass_0_264_288 : Int := Stream.word (prismNat% 67001010264288)
theorem proved_0_264_288 : Run g0 (trace g0 (zeros base)) base cols_0_264_288 mass_0_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_264_288
end
end Thomson.Prism.Route.B1.Side67
