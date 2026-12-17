import PrismQuartet
import PrismPrep35
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_35_1 : Nat := prismNat% 244003510000
theorem paid_35_1 : Same (cost all 1 [35]) (tot_35_1:Int) :=
  pay_four (n:=35) plan35 (by decide +kernel)
#print axioms paid_35_1
end
end Thomson.Prism.Route.Fold.U
