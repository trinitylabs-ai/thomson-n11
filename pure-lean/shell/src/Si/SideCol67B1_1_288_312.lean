import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_288_312 : List Nat := [prismNat% 67000000010288,prismNat% 67000000010289,prismNat% 67000000010290,prismNat% 67000000010291,prismNat% 67000000010292,prismNat% 67000000010293,prismNat% 67000000010294,prismNat% 67000000010295,prismNat% 67000000010296,prismNat% 67000000010297,prismNat% 67000000010298,prismNat% 67000000010299,prismNat% 67000000010300,prismNat% 67000000010301,prismNat% 67000000010302,prismNat% 67000000010303,prismNat% 67000000010304,prismNat% 67000000010305,prismNat% 67000000010306,prismNat% 67000000010307,prismNat% 67000000010308,prismNat% 67000000010309,prismNat% 67000000010310,prismNat% 67000000010311]
def mass_1_288_312 : Int := Stream.word (prismNat% 67001011288312)
theorem proved_1_288_312 : Run g1 (trace g1 (zeros base)) base cols_1_288_312 mass_1_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_288_312
end
end Thomson.Prism.Route.B1.Side67
