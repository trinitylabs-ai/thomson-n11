import PrismQuartet
import PrismPrep9
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_9_0 : Nat := prismNat% 244000900000
theorem paid_9_0 : Same (cost all 0 [9]) (tot_9_0:Int) :=
  pay_four (n:=9) plan9 (by decide +kernel)
#print axioms paid_9_0
end
end Thomson.Prism.Route.Fold.U
