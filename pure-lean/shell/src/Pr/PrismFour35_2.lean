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
def tot_35_2 : Nat := prismNat% 244003520000
theorem paid_35_2 : Same (cost all 2 [35]) (tot_35_2:Int) :=
  pay_four (n:=35) plan35 (by decide +kernel)
#print axioms paid_35_2
end
end Thomson.Prism.Route.Fold.U
