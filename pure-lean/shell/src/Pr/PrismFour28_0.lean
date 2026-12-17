import PrismQuartet
import PrismPrep28
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_28_0 : Nat := prismNat% 244002800000
theorem paid_28_0 : Same (cost all 0 [28]) (tot_28_0:Int) :=
  pay_four (n:=28) plan28 (by decide +kernel)
#print axioms paid_28_0
end
end Thomson.Prism.Route.Fold.U
