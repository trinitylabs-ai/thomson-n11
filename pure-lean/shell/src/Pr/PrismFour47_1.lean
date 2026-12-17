import PrismQuartet
import PrismPrep47
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_47_1 : Nat := prismNat% 244004710000
theorem paid_47_1 : Same (cost all 1 [47]) (tot_47_1:Int) :=
  pay_four (n:=47) plan47 (by decide +kernel)
#print axioms paid_47_1
end
end Thomson.Prism.Route.Fold.U
