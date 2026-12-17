import PrismCarry
import PrismLiteral
import EarlyJetPrice74Data
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6400000
def amount_r3_0_0_20 : Nat := prismNat% 121000300020
theorem prefix_r3_0_0_20 : Same (Fold.evaluate 0 0 (all 3) 0 20) (amount_r3_0_0_20:Int) :=
  pack_ok (by decide +kernel)
#print axioms prefix_r3_0_0_20
def amount_r3_0_0_27 : Nat := prismNat% 121000300027
theorem prefix_r3_0_0_27 : Same (Fold.evaluate 0 0 (all 3) 0 27) (amount_r3_0_0_27:Int) :=
  carry (k:=7) prefix_r3_0_0_20 (by decide +kernel)
#print axioms prefix_r3_0_0_27
def u_3_0_0 : Nat := prismNat% 93000300000
theorem row_3_0_0 : Same (Fold.evaluate 0 0 (all 3) 0 30) (u_3_0_0:Int) :=
  carry (k:=3) prefix_r3_0_0_27 (by decide +kernel)
#print axioms row_3_0_0
end
end Thomson.Prism.Route.Fold.U
