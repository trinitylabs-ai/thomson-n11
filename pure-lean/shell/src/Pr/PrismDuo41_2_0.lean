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
def du_41_2_0 : Nat := prismNat% 242004120000
theorem duo_41_2_0 : Same (stage 2 0 (all 41) + stage 2 1 (all 41)) (du_41_2_0:Int) :=
  pay_two plan41 (by decide +kernel)
#print axioms duo_41_2_0
end
end Thomson.Prism.Route.Fold.U
