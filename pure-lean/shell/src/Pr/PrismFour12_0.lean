import PrismQuartet
import PrismPrep12
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_12_0 : Nat := prismNat% 244001200000
theorem paid_12_0 : Same (cost all 0 [12]) (tot_12_0:Int) :=
  pay_four (n:=12) plan12 (by decide +kernel)
#print axioms paid_12_0
end
end Thomson.Prism.Route.Fold.U
