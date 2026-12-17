import PrismQuartet
import PrismPrep7
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_7_0 : Nat := prismNat% 244000700000
theorem paid_7_0 : Same (cost all 0 [7]) (tot_7_0:Int) :=
  pay_four (n:=7) plan7 (by decide +kernel)
#print axioms paid_7_0
end
end Thomson.Prism.Route.Fold.U
