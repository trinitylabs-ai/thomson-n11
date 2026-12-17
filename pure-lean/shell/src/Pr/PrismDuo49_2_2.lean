import PrismDuo
import PrismPrep49
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_49_2_2 : Nat := prismNat% 242004920002
theorem duo_49_2_2 : Same (stage 2 2 (all 49) + stage 2 3 (all 49)) (du_49_2_2:Int) :=
  pay_two plan49 (by decide +kernel)
#print axioms duo_49_2_2
end
end Thomson.Prism.Route.Fold.U
