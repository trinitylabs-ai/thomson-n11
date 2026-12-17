import PrismQuartet
import PrismPrep14
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_14_1 : Nat := prismNat% 244001410000
theorem paid_14_1 : Same (cost all 1 [14]) (tot_14_1:Int) :=
  pay_four (n:=14) plan14 (by decide +kernel)
#print axioms paid_14_1
end
end Thomson.Prism.Route.Fold.U
