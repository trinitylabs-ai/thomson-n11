import PrismQuartet
import PrismPrep41
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_41_0 : Nat := prismNat% 244004100000
theorem paid_41_0 : Same (cost all 0 [41]) (tot_41_0:Int) :=
  pay_four (n:=41) plan41 (by decide +kernel)
#print axioms paid_41_0
end
end Thomson.Prism.Route.Fold.U
