import PrismQuartet
import PrismPrep31
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_31_0 : Nat := prismNat% 244003100000
theorem paid_31_0 : Same (cost all 0 [31]) (tot_31_0:Int) :=
  pay_four (n:=31) plan31 (by decide +kernel)
#print axioms paid_31_0
end
end Thomson.Prism.Route.Fold.U
