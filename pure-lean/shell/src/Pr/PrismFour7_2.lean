import PrismQuartet
import PrismPrep7
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_7_2 : Nat := prismNat% 244000720000
theorem paid_7_2 : Same (cost all 2 [7]) (tot_7_2:Int) :=
  pay_four (n:=7) plan7 (by decide +kernel)
#print axioms paid_7_2
end
end Thomson.Prism.Route.Fold.U
