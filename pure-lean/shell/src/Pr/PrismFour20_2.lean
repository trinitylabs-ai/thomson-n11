import PrismQuartet
import PrismPrep20
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_20_2 : Nat := prismNat% 244002020000
theorem paid_20_2 : Same (cost all 2 [20]) (tot_20_2:Int) :=
  pay_four (n:=20) plan20 (by decide +kernel)
#print axioms paid_20_2
end
end Thomson.Prism.Route.Fold.U
