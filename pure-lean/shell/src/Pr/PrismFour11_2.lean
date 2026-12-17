import PrismQuartet
import PrismPrep11
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_11_2 : Nat := prismNat% 244001120000
theorem paid_11_2 : Same (cost all 2 [11]) (tot_11_2:Int) :=
  pay_four (n:=11) plan11 (by decide +kernel)
#print axioms paid_11_2
end
end Thomson.Prism.Route.Fold.U
