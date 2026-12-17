import PrismQuartet
import PrismPrep13
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_13_1 : Nat := prismNat% 244001310000
theorem paid_13_1 : Same (cost all 1 [13]) (tot_13_1:Int) :=
  pay_four (n:=13) plan13 (by decide +kernel)
#print axioms paid_13_1
end
end Thomson.Prism.Route.Fold.U
