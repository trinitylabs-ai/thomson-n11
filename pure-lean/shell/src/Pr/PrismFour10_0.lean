import PrismQuartet
import PrismPrep10
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_10_0 : Nat := prismNat% 244001000000
theorem paid_10_0 : Same (cost all 0 [10]) (tot_10_0:Int) :=
  pay_four (n:=10) plan10 (by decide +kernel)
#print axioms paid_10_0
end
end Thomson.Prism.Route.Fold.U
