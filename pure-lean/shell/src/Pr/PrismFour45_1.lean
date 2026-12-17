import PrismQuartet
import PrismPrep45
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_45_1 : Nat := prismNat% 244004510000
theorem paid_45_1 : Same (cost all 1 [45]) (tot_45_1:Int) :=
  pay_four (n:=45) plan45 (by decide +kernel)
#print axioms paid_45_1
end
end Thomson.Prism.Route.Fold.U
