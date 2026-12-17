import PrismQuartet
import PrismPrep19
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_19_0 : Nat := prismNat% 244001900000
theorem paid_19_0 : Same (cost all 0 [19]) (tot_19_0:Int) :=
  pay_four (n:=19) plan19 (by decide +kernel)
#print axioms paid_19_0
end
end Thomson.Prism.Route.Fold.U
