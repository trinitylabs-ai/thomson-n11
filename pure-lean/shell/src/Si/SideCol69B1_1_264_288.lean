import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_264_288 : List Nat := [prismNat% 69000000010264,prismNat% 69000000010265,prismNat% 69000000010266,prismNat% 69000000010267,prismNat% 69000000010268,prismNat% 69000000010269,prismNat% 69000000010270,prismNat% 69000000010271,prismNat% 69000000010272,prismNat% 69000000010273,prismNat% 69000000010274,prismNat% 69000000010275,prismNat% 69000000010276,prismNat% 69000000010277,prismNat% 69000000010278,prismNat% 69000000010279,prismNat% 69000000010280,prismNat% 69000000010281,prismNat% 69000000010282,prismNat% 69000000010283,prismNat% 69000000010284,prismNat% 69000000010285,prismNat% 69000000010286,prismNat% 69000000010287]
def mass_1_264_288 : Int := Stream.word (prismNat% 69001011264288)
theorem proved_1_264_288 : Run g1 (trace g1 (zeros base)) base cols_1_264_288 mass_1_264_288 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_264_288
end
end Thomson.Prism.Route.B1.Side69
