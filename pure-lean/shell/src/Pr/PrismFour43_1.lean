import PrismQuartet
import PrismPrep43
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_43_1 : Nat := prismNat% 244004310000
theorem paid_43_1 : Same (cost all 1 [43]) (tot_43_1:Int) :=
  pay_four (n:=43) plan43 (by decide +kernel)
#print axioms paid_43_1
end
end Thomson.Prism.Route.Fold.U
