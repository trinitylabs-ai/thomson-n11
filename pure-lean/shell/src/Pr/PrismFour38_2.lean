import PrismQuartet
import PrismPrep38
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_38_2 : Nat := prismNat% 244003820000
theorem paid_38_2 : Same (cost all 2 [38]) (tot_38_2:Int) :=
  pay_four (n:=38) plan38 (by decide +kernel)
#print axioms paid_38_2
end
end Thomson.Prism.Route.Fold.U
