import PrismQuartet
import PrismPrep51
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_51_0 : Nat := prismNat% 244005100000
theorem paid_51_0 : Same (cost all 0 [51]) (tot_51_0:Int) :=
  pay_four (n:=51) plan51 (by decide +kernel)
#print axioms paid_51_0
end
end Thomson.Prism.Route.Fold.U
