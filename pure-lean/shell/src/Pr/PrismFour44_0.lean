import PrismQuartet
import PrismPrep44
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_44_0 : Nat := prismNat% 244004400000
theorem paid_44_0 : Same (cost all 0 [44]) (tot_44_0:Int) :=
  pay_four (n:=44) plan44 (by decide +kernel)
#print axioms paid_44_0
end
end Thomson.Prism.Route.Fold.U
