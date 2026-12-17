import PrismDuo
import PrismPrep5
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_5_0_0 : Nat := prismNat% 242000500000
theorem duo_5_0_0 : Same (stage 0 0 (all 5) + stage 0 1 (all 5)) (du_5_0_0:Int) :=
  pay_two plan5 (by decide +kernel)
#print axioms duo_5_0_0
end
end Thomson.Prism.Route.Fold.U
