import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_288_312 : List Nat := [prismNat% 69000000020288,prismNat% 69000000020289,prismNat% 69000000020290,prismNat% 69000000020291,prismNat% 69000000020292,prismNat% 69000000020293,prismNat% 69000000020294,prismNat% 69000000020295,prismNat% 69000000020296,prismNat% 69000000020297,prismNat% 69000000020298,prismNat% 69000000020299,prismNat% 69000000020300,prismNat% 69000000020301,prismNat% 69000000020302,prismNat% 69000000020303,prismNat% 69000000020304,prismNat% 69000000020305,prismNat% 69000000020306,prismNat% 69000000020307,prismNat% 69000000020308,prismNat% 69000000020309,prismNat% 69000000020310,prismNat% 69000000020311]
def mass_0_288_312 : Int := Stream.word (prismNat% 69001020288312)
theorem proved_0_288_312 : Run g0 (trace g0 (zeros base)) base cols_0_288_312 mass_0_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_288_312
end
end Thomson.Prism.Route.B2.Side69
