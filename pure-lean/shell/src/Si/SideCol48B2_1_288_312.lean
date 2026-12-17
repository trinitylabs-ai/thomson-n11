import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_288_312 : List Nat := [prismNat% 48000000020288,prismNat% 48000000020289,prismNat% 48000000020290,prismNat% 48000000020291,prismNat% 48000000020292,prismNat% 48000000020293,prismNat% 48000000020294,prismNat% 48000000020295,prismNat% 48000000020296,prismNat% 48000000020297,prismNat% 48000000020298,prismNat% 48000000020299,prismNat% 48000000020300,prismNat% 48000000020301,prismNat% 48000000020302,prismNat% 48000000020303,prismNat% 48000000020304,prismNat% 48000000020305,prismNat% 48000000020306,prismNat% 48000000020307,prismNat% 48000000020308,prismNat% 48000000020309,prismNat% 48000000020310,prismNat% 48000000020311]
def mass_1_288_312 : Int := Stream.word (prismNat% 48001021288312)
theorem proved_1_288_312 : Run g1 (trace g1 (zeros base)) base cols_1_288_312 mass_1_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_288_312
end
end Thomson.Prism.Route.B2.Side48
