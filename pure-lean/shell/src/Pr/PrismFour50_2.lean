import PrismQuartet
import PrismPrep50
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_50_2 : Nat := prismNat% 244005020000
theorem paid_50_2 : Same (cost all 2 [50]) (tot_50_2:Int) :=
  pay_four (n:=50) plan50 (by decide +kernel)
#print axioms paid_50_2
end
end Thomson.Prism.Route.Fold.U
