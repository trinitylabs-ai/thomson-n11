import PrismDuo
import PrismPrep22
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_22_2_2 : Nat := prismNat% 242002220002
theorem duo_22_2_2 : Same (stage 2 2 (all 22) + stage 2 3 (all 22)) (du_22_2_2:Int) :=
  pay_two plan22 (by decide +kernel)
#print axioms duo_22_2_2
end
end Thomson.Prism.Route.Fold.U
