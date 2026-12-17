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
def tot_6_2 : Nat := prismNat% 244000620000
theorem paid_6_2 : Same (cost all 2 [6]) (tot_6_2:Int) :=
  pay_four (n:=6) plan6 (by decide +kernel)
#print axioms paid_6_2
end
end Thomson.Prism.Route.Fold.U
