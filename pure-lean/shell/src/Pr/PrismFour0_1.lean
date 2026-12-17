import PrismQuartet
import PrismPrep0
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_0_1 : Nat := prismNat% 244000010000
theorem paid_0_1 : Same (cost all 1 [0]) (tot_0_1:Int) :=
  pay_four (n:=0) plan0 (by decide +kernel)
#print axioms paid_0_1
end
end Thomson.Prism.Route.Fold.U
