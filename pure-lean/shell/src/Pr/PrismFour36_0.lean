import PrismQuartet
import PrismPrep36
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_36_0 : Nat := prismNat% 244003600000
theorem paid_36_0 : Same (cost all 0 [36]) (tot_36_0:Int) :=
  pay_four (n:=36) plan36 (by decide +kernel)
#print axioms paid_36_0
end
end Thomson.Prism.Route.Fold.U
