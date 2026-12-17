import PrismQuartet
import PrismPrep15
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_15_0 : Nat := prismNat% 244001500000
theorem paid_15_0 : Same (cost all 0 [15]) (tot_15_0:Int) :=
  pay_four (n:=15) plan15 (by decide +kernel)
#print axioms paid_15_0
end
end Thomson.Prism.Route.Fold.U
