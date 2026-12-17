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
def tot_19_2 : Nat := prismNat% 244001920000
theorem paid_19_2 : Same (cost all 2 [19]) (tot_19_2:Int) :=
  pay_four (n:=19) plan19 (by decide +kernel)
#print axioms paid_19_2
end
end Thomson.Prism.Route.Fold.U
