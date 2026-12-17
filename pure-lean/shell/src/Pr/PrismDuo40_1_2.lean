import PrismDuo
import PrismPrep40
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_40_1_2 : Nat := prismNat% 242004010002
theorem duo_40_1_2 : Same (stage 1 2 (all 40) + stage 1 3 (all 40)) (du_40_1_2:Int) :=
  pay_two plan40 (by decide +kernel)
#print axioms duo_40_1_2
end
end Thomson.Prism.Route.Fold.U
