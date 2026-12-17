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
def tot_44_2 : Nat := prismNat% 244004420000
theorem paid_44_2 : Same (cost all 2 [44]) (tot_44_2:Int) :=
  pay_four (n:=44) plan44 (by decide +kernel)
#print axioms paid_44_2
end
end Thomson.Prism.Route.Fold.U
