import PrismDuo
import PrismPrep41
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_41_1_2 : Nat := prismNat% 242004110002
theorem duo_41_1_2 : Same (stage 1 2 (all 41) + stage 1 3 (all 41)) (du_41_1_2:Int) :=
  pay_two plan41 (by decide +kernel)
#print axioms duo_41_1_2
end
end Thomson.Prism.Route.Fold.U
