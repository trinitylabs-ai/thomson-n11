import PrismDuo
import PrismPrep53
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_53_1_0 : Nat := prismNat% 242005310000
theorem duo_53_1_0 : Same (stage 1 0 (all 53) + stage 1 1 (all 53)) (du_53_1_0:Int) :=
  pay_two plan53 (by decide +kernel)
#print axioms duo_53_1_0
end
end Thomson.Prism.Route.Fold.U
