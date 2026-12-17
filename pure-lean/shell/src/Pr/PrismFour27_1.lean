import PrismQuartet
import PrismPrep27
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_27_1 : Nat := prismNat% 244002710000
theorem paid_27_1 : Same (cost all 1 [27]) (tot_27_1:Int) :=
  pay_four (n:=27) plan27 (by decide +kernel)
#print axioms paid_27_1
end
end Thomson.Prism.Route.Fold.U
