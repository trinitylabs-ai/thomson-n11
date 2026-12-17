import PrismQuartet
import PrismPrep25
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_25_0 : Nat := prismNat% 244002500000
theorem paid_25_0 : Same (cost all 0 [25]) (tot_25_0:Int) :=
  pay_four (n:=25) plan25 (by decide +kernel)
#print axioms paid_25_0
end
end Thomson.Prism.Route.Fold.U
