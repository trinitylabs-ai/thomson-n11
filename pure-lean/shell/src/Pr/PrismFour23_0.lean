import PrismQuartet
import PrismPrep23
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_23_0 : Nat := prismNat% 244002300000
theorem paid_23_0 : Same (cost all 0 [23]) (tot_23_0:Int) :=
  pay_four (n:=23) plan23 (by decide +kernel)
#print axioms paid_23_0
end
end Thomson.Prism.Route.Fold.U
