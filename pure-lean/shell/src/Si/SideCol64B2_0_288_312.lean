import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_288_312 : List Nat := [prismNat% 64000000020288,prismNat% 64000000020289,prismNat% 64000000020290,prismNat% 64000000020291,prismNat% 64000000020292,prismNat% 64000000020293,prismNat% 64000000020294,prismNat% 64000000020295,prismNat% 64000000020296,prismNat% 64000000020297,prismNat% 64000000020298,prismNat% 64000000020299,prismNat% 64000000020300,prismNat% 64000000020301,prismNat% 64000000020302,prismNat% 64000000020303,prismNat% 64000000020304,prismNat% 64000000020305,prismNat% 64000000020306,prismNat% 64000000020307,prismNat% 64000000020308,prismNat% 64000000020309,prismNat% 64000000020310,prismNat% 64000000020311]
def mass_0_288_312 : Int := Stream.word (prismNat% 64001020288312)
theorem proved_0_288_312 : Run g0 (trace g0 (zeros base)) base cols_0_288_312 mass_0_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_288_312
end
end Thomson.Prism.Route.B2.Side64
