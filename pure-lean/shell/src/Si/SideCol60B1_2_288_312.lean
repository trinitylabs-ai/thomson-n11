import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_288_312 : List Nat := [prismNat% 60000000010288,prismNat% 60000000010289,prismNat% 60000000010290,prismNat% 60000000010291,prismNat% 60000000010292,prismNat% 60000000010293,prismNat% 60000000010294,prismNat% 60000000010295,prismNat% 60000000010296,prismNat% 60000000010297,prismNat% 60000000010298,prismNat% 60000000010299,prismNat% 60000000010300,prismNat% 60000000010301,prismNat% 60000000010302,prismNat% 60000000010303,prismNat% 60000000010304,prismNat% 60000000010305,prismNat% 60000000010306,prismNat% 60000000010307,prismNat% 60000000010308,prismNat% 60000000010309,prismNat% 60000000010310,prismNat% 60000000010311]
def mass_2_288_312 : Int := Stream.word (prismNat% 60001012288312)
theorem proved_2_288_312 : Run g2 (trace g2 (zeros base)) base cols_2_288_312 mass_2_288_312 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_288_312
end
end Thomson.Prism.Route.B1.Side60
