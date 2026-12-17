import PrismQuartet
import PrismPrep29
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_29_1 : Nat := prismNat% 244002910000
theorem paid_29_1 : Same (cost all 1 [29]) (tot_29_1:Int) :=
  pay_four (n:=29) plan29 (by decide +kernel)
#print axioms paid_29_1
end
end Thomson.Prism.Route.Fold.U
