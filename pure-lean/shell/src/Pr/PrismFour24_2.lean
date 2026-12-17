import PrismQuartet
import PrismPrep24
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_24_2 : Nat := prismNat% 244002420000
theorem paid_24_2 : Same (cost all 2 [24]) (tot_24_2:Int) :=
  pay_four (n:=24) plan24 (by decide +kernel)
#print axioms paid_24_2
end
end Thomson.Prism.Route.Fold.U
