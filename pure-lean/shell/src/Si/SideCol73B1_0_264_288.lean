import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_264_288 : List Nat := [prismNat% 73000000010264,prismNat% 73000000010265,prismNat% 73000000010266,prismNat% 73000000010267,prismNat% 73000000010268,prismNat% 73000000010269,prismNat% 73000000010270,prismNat% 73000000010271,prismNat% 73000000010272,prismNat% 73000000010273,prismNat% 73000000010274,prismNat% 73000000010275,prismNat% 73000000010276,prismNat% 73000000010277,prismNat% 73000000010278,prismNat% 73000000010279,prismNat% 73000000010280,prismNat% 73000000010281,prismNat% 73000000010282,prismNat% 73000000010283,prismNat% 73000000010284,prismNat% 73000000010285,prismNat% 73000000010286,prismNat% 73000000010287]
def mass_0_264_288 : Int := Stream.word (prismNat% 73001010264288)
theorem proved_0_264_288 : Run g0 (trace g0 (zeros base)) base cols_0_264_288 mass_0_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_264_288
end
end Thomson.Prism.Route.B1.Side73
