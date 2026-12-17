import PrismQuartet
import PrismPrep22
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_22_0 : Nat := prismNat% 244002200000
theorem paid_22_0 : Same (cost all 0 [22]) (tot_22_0:Int) :=
  pay_four (n:=22) plan22 (by decide +kernel)
#print axioms paid_22_0
end
end Thomson.Prism.Route.Fold.U
