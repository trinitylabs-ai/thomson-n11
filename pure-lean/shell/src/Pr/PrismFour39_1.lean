import PrismQuartet
import PrismPrep39
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_39_1 : Nat := prismNat% 244003910000
theorem paid_39_1 : Same (cost all 1 [39]) (tot_39_1:Int) :=
  pay_four (n:=39) plan39 (by decide +kernel)
#print axioms paid_39_1
end
end Thomson.Prism.Route.Fold.U
