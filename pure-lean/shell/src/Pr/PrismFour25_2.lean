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
def tot_25_2 : Nat := prismNat% 244002520000
theorem paid_25_2 : Same (cost all 2 [25]) (tot_25_2:Int) :=
  pay_four (n:=25) plan25 (by decide +kernel)
#print axioms paid_25_2
end
end Thomson.Prism.Route.Fold.U
