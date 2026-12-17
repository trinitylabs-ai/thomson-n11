import PrismQuartet
import PrismPrep3
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_3_1 : Nat := prismNat% 244000310000
theorem paid_3_1 : Same (cost all 1 [3]) (tot_3_1:Int) :=
  pay_four (n:=3) plan3 (by decide +kernel)
#print axioms paid_3_1
end
end Thomson.Prism.Route.Fold.U
