import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_288_312 : List Nat := [prismNat% 60000000020288,prismNat% 60000000020289,prismNat% 60000000020290,prismNat% 60000000020291,prismNat% 60000000020292,prismNat% 60000000020293,prismNat% 60000000020294,prismNat% 60000000020295,prismNat% 60000000020296,prismNat% 60000000020297,prismNat% 60000000020298,prismNat% 60000000020299,prismNat% 60000000020300,prismNat% 60000000020301,prismNat% 60000000020302,prismNat% 60000000020303,prismNat% 60000000020304,prismNat% 60000000020305,prismNat% 60000000020306,prismNat% 60000000020307,prismNat% 60000000020308,prismNat% 60000000020309,prismNat% 60000000020310,prismNat% 60000000020311]
def mass_2_288_312 : Int := Stream.word (prismNat% 60001022288312)
theorem proved_2_288_312 : Run g2 (trace g2 (zeros base)) base cols_2_288_312 mass_2_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_288_312
end
end Thomson.Prism.Route.B2.Side60
