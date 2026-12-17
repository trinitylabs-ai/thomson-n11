import PrismPrep54
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def u_54_2_2 : Nat := prismNat% 93005422000
theorem row_54_2_2 : Same (Fold.evaluate 2 2 (all 54) 0 30) (u_54_2_2:Int) :=
  pay_table plan54 (by decide +kernel)
#print axioms row_54_2_2
end
end Thomson.Prism.Route.Fold.U
