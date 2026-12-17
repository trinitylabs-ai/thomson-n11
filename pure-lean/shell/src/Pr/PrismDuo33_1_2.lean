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
def du_33_1_2 : Nat := prismNat% 242003310002
theorem duo_33_1_2 : Same (stage 1 2 (all 33) + stage 1 3 (all 33)) (du_33_1_2:Int) :=
  pay_two plan33 (by decide +kernel)
#print axioms duo_33_1_2
end
end Thomson.Prism.Route.Fold.U
