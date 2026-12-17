import PrismQuartet
import PrismPrep26
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_26_1 : Nat := prismNat% 244002610000
theorem paid_26_1 : Same (cost all 1 [26]) (tot_26_1:Int) :=
  pay_four (n:=26) plan26 (by decide +kernel)
#print axioms paid_26_1
end
end Thomson.Prism.Route.Fold.U
