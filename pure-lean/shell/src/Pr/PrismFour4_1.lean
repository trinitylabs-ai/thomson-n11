import PrismQuartet
import PrismPrep4
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_4_1 : Nat := prismNat% 244000410000
theorem paid_4_1 : Same (cost all 1 [4]) (tot_4_1:Int) :=
  pay_four (n:=4) plan4 (by decide +kernel)
#print axioms paid_4_1
end
end Thomson.Prism.Route.Fold.U
