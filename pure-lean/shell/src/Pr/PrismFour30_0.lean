import PrismQuartet
import PrismPrep30
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_30_0 : Nat := prismNat% 244003000000
theorem paid_30_0 : Same (cost all 0 [30]) (tot_30_0:Int) :=
  pay_four (n:=30) plan30 (by decide +kernel)
#print axioms paid_30_0
end
end Thomson.Prism.Route.Fold.U
