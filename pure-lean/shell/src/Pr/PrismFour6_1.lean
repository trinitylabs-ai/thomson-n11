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
def tot_6_1 : Nat := prismNat% 244000610000
theorem paid_6_1 : Same (cost all 1 [6]) (tot_6_1:Int) :=
  pay_four (n:=6) plan6 (by decide +kernel)
#print axioms paid_6_1
end
end Thomson.Prism.Route.Fold.U
