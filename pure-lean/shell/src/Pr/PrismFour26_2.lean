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
def tot_26_2 : Nat := prismNat% 244002620000
theorem paid_26_2 : Same (cost all 2 [26]) (tot_26_2:Int) :=
  pay_four (n:=26) plan26 (by decide +kernel)
#print axioms paid_26_2
end
end Thomson.Prism.Route.Fold.U
