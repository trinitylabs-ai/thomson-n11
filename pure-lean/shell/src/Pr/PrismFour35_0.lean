import PrismQuartet
import PrismPrep35
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_35_0 : Nat := prismNat% 244003500000
theorem paid_35_0 : Same (cost all 0 [35]) (tot_35_0:Int) :=
  pay_four (n:=35) plan35 (by decide +kernel)
#print axioms paid_35_0
end
end Thomson.Prism.Route.Fold.U
