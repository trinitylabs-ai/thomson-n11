import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_288_312 : List Nat := [prismNat% 73000000020288,prismNat% 73000000020289,prismNat% 73000000020290,prismNat% 73000000020291,prismNat% 73000000020292,prismNat% 73000000020293,prismNat% 73000000020294,prismNat% 73000000020295,prismNat% 73000000020296,prismNat% 73000000020297,prismNat% 73000000020298,prismNat% 73000000020299,prismNat% 73000000020300,prismNat% 73000000020301,prismNat% 73000000020302,prismNat% 73000000020303,prismNat% 73000000020304,prismNat% 73000000020305,prismNat% 73000000020306,prismNat% 73000000020307,prismNat% 73000000020308,prismNat% 73000000020309,prismNat% 73000000020310,prismNat% 73000000020311]
def mass_1_288_312 : Int := Stream.word (prismNat% 73001021288312)
theorem proved_1_288_312 : Run g1 (trace g1 (zeros base)) base cols_1_288_312 mass_1_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_288_312
end
end Thomson.Prism.Route.B2.Side73
