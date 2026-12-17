import PrismQuartet
import PrismPrep2
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_2_2 : Nat := prismNat% 244000220000
theorem paid_2_2 : Same (cost all 2 [2]) (tot_2_2:Int) :=
  pay_four (n:=2) plan2 (by decide +kernel)
#print axioms paid_2_2
end
end Thomson.Prism.Route.Fold.U
