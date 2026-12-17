import PrismQuartet
import PrismPrep48
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_48_0 : Nat := prismNat% 244004800000
theorem paid_48_0 : Same (cost all 0 [48]) (tot_48_0:Int) :=
  pay_four (n:=48) plan48 (by decide +kernel)
#print axioms paid_48_0
end
end Thomson.Prism.Route.Fold.U
