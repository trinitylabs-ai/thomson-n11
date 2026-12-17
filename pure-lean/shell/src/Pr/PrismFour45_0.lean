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
def tot_45_0 : Nat := prismNat% 244004500000
theorem paid_45_0 : Same (cost all 0 [45]) (tot_45_0:Int) :=
  pay_four (n:=45) plan45 (by decide +kernel)
#print axioms paid_45_0
end
end Thomson.Prism.Route.Fold.U
