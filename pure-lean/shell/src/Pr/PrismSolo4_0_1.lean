import PrismPrep4
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def u_4_0_1 : Nat := prismNat% 93000401000
theorem row_4_0_1 : Same (Fold.evaluate 0 1 (all 4) 0 30) (u_4_0_1:Int) :=
  pay_table plan4 (by decide +kernel)
#print axioms row_4_0_1
end
end Thomson.Prism.Route.Fold.U
