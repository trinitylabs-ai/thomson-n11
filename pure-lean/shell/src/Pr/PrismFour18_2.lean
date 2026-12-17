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
def tot_18_2 : Nat := prismNat% 244001820000
theorem paid_18_2 : Same (cost all 2 [18]) (tot_18_2:Int) :=
  pay_four (n:=18) plan18 (by decide +kernel)
#print axioms paid_18_2
end
end Thomson.Prism.Route.Fold.U
