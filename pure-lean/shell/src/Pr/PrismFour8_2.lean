import PrismQuartet
import PrismPrep8
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def tot_8_2 : Nat := prismNat% 244000820000
theorem paid_8_2 : Same (cost all 2 [8]) (tot_8_2:Int) :=
  pay_four (n:=8) plan8 (by decide +kernel)
#print axioms paid_8_2
end
end Thomson.Prism.Route.Fold.U
