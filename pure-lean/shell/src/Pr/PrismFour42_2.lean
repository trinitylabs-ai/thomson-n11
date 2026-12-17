import PrismQuartet
import PrismPrep42
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_42_2 : Nat := prismNat% 244004220000
theorem paid_42_2 : Same (cost all 2 [42]) (tot_42_2:Int) :=
  pay_four (n:=42) plan42 (by decide +kernel)
#print axioms paid_42_2
end
end Thomson.Prism.Route.Fold.U
