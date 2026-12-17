import PrismQuartet
import PrismPrep17
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_17_2 : Nat := prismNat% 244001720000
theorem paid_17_2 : Same (cost all 2 [17]) (tot_17_2:Int) :=
  pay_four (n:=17) plan17 (by decide +kernel)
#print axioms paid_17_2
end
end Thomson.Prism.Route.Fold.U
