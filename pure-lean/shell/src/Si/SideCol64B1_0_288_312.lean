import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_288_312 : List Nat := [prismNat% 64000000010288,prismNat% 64000000010289,prismNat% 64000000010290,prismNat% 64000000010291,prismNat% 64000000010292,prismNat% 64000000010293,prismNat% 64000000010294,prismNat% 64000000010295,prismNat% 64000000010296,prismNat% 64000000010297,prismNat% 64000000010298,prismNat% 64000000010299,prismNat% 64000000010300,prismNat% 64000000010301,prismNat% 64000000010302,prismNat% 64000000010303,prismNat% 64000000010304,prismNat% 64000000010305,prismNat% 64000000010306,prismNat% 64000000010307,prismNat% 64000000010308,prismNat% 64000000010309,prismNat% 64000000010310,prismNat% 64000000010311]
def mass_0_288_312 : Int := Stream.word (prismNat% 64001010288312)
theorem proved_0_288_312 : Run g0 (trace g0 (zeros base)) base cols_0_288_312 mass_0_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_288_312
end
end Thomson.Prism.Route.B1.Side64
