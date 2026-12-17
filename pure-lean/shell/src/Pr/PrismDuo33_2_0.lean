import PrismDuo
import PrismPrep33
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_33_2_0 : Nat := prismNat% 242003320000
theorem duo_33_2_0 : Same (stage 2 0 (all 33) + stage 2 1 (all 33)) (du_33_2_0:Int) :=
  pay_two plan33 (by decide +kernel)
#print axioms duo_33_2_0
end
end Thomson.Prism.Route.Fold.U
