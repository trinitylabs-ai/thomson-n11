import PrismQuartet
import PrismPrep37
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_37_1 : Nat := prismNat% 244003710000
theorem paid_37_1 : Same (cost all 1 [37]) (tot_37_1:Int) :=
  pay_four (n:=37) plan37 (by decide +kernel)
#print axioms paid_37_1
end
end Thomson.Prism.Route.Fold.U
