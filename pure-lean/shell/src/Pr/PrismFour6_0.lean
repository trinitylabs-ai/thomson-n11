import PrismQuartet
import PrismPrep6
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_6_0 : Nat := prismNat% 244000600000
theorem paid_6_0 : Same (cost all 0 [6]) (tot_6_0:Int) :=
  pay_four (n:=6) plan6 (by decide +kernel)
#print axioms paid_6_0
end
end Thomson.Prism.Route.Fold.U
