import PrismDuo
import PrismPrep34
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_34_0_0 : Nat := prismNat% 242003400000
theorem duo_34_0_0 : Same (stage 0 0 (all 34) + stage 0 1 (all 34)) (du_34_0_0:Int) :=
  pay_two plan34 (by decide +kernel)
#print axioms duo_34_0_0
end
end Thomson.Prism.Route.Fold.U
