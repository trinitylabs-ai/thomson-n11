import PrismDuo
import PrismPrep32
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def du_32_1_0 : Nat := prismNat% 242003210000
theorem duo_32_1_0 : Same (stage 1 0 (all 32) + stage 1 1 (all 32)) (du_32_1_0:Int) :=
  pay_two plan32 (by decide +kernel)
#print axioms duo_32_1_0
end
end Thomson.Prism.Route.Fold.U
