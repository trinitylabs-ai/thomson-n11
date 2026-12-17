import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_264_288 : List Nat := [prismNat% 64000000010264,prismNat% 64000000010265,prismNat% 64000000010266,prismNat% 64000000010267,prismNat% 64000000010268,prismNat% 64000000010269,prismNat% 64000000010270,prismNat% 64000000010271,prismNat% 64000000010272,prismNat% 64000000010273,prismNat% 64000000010274,prismNat% 64000000010275,prismNat% 64000000010276,prismNat% 64000000010277,prismNat% 64000000010278,prismNat% 64000000010279,prismNat% 64000000010280,prismNat% 64000000010281,prismNat% 64000000010282,prismNat% 64000000010283,prismNat% 64000000010284,prismNat% 64000000010285,prismNat% 64000000010286,prismNat% 64000000010287]
def mass_0_264_288 : Int := Stream.word (prismNat% 64001010264288)
theorem proved_0_264_288 : Run g0 (trace g0 (zeros base)) base cols_0_264_288 mass_0_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_264_288
end
end Thomson.Prism.Route.B1.Side64
