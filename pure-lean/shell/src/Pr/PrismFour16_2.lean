import PrismQuartet
import PrismPrep16
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_16_2 : Nat := prismNat% 244001620000
theorem paid_16_2 : Same (cost all 2 [16]) (tot_16_2:Int) :=
  pay_four (n:=16) plan16 (by decide +kernel)
#print axioms paid_16_2
end
end Thomson.Prism.Route.Fold.U
