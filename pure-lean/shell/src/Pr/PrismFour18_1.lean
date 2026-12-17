import PrismQuartet
import PrismPrep18
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_18_1 : Nat := prismNat% 244001810000
theorem paid_18_1 : Same (cost all 1 [18]) (tot_18_1:Int) :=
  pay_four (n:=18) plan18 (by decide +kernel)
#print axioms paid_18_1
end
end Thomson.Prism.Route.Fold.U
