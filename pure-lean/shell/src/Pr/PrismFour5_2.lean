import PrismQuartet
import PrismPrep5
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_5_2 : Nat := prismNat% 244000520000
theorem paid_5_2 : Same (cost all 2 [5]) (tot_5_2:Int) :=
  pay_four (n:=5) plan5 (by decide +kernel)
#print axioms paid_5_2
end
end Thomson.Prism.Route.Fold.U
