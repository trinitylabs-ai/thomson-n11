import PrismDuo
import PrismPrep30
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_30_2_0 : Nat := prismNat% 242003020000
theorem duo_30_2_0 : Same (stage 2 0 (all 30) + stage 2 1 (all 30)) (du_30_2_0:Int) :=
  pay_two plan30 (by decide +kernel)
#print axioms duo_30_2_0
end
end Thomson.Prism.Route.Fold.U
