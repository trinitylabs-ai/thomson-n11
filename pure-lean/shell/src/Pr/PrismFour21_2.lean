import PrismQuartet
import PrismPrep21
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_21_2 : Nat := prismNat% 244002120000
theorem paid_21_2 : Same (cost all 2 [21]) (tot_21_2:Int) :=
  pay_four (n:=21) plan21 (by decide +kernel)
#print axioms paid_21_2
end
end Thomson.Prism.Route.Fold.U
