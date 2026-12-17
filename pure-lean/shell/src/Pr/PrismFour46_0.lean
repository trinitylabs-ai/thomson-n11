import PrismQuartet
import PrismPrep46
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_46_0 : Nat := prismNat% 244004600000
theorem paid_46_0 : Same (cost all 0 [46]) (tot_46_0:Int) :=
  pay_four (n:=46) plan46 (by decide +kernel)
#print axioms paid_46_0
end
end Thomson.Prism.Route.Fold.U
