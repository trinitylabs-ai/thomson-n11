import PrismCarry
import PrismLiteral
import EarlyJetPrice74Data
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6400000
def amount_r0_0_3_20 : Nat := prismNat% 121000003020
theorem prefix_r0_0_3_20 : Same (Fold.evaluate 0 3 (all 0) 0 20) (amount_r0_0_3_20:Int) :=
  pack_ok (by decide +kernel)
#print axioms prefix_r0_0_3_20
def amount_r0_0_3_27 : Nat := prismNat% 121000003027
theorem prefix_r0_0_3_27 : Same (Fold.evaluate 0 3 (all 0) 0 27) (amount_r0_0_3_27:Int) :=
  carry (k:=7) prefix_r0_0_3_20 (by decide +kernel)
#print axioms prefix_r0_0_3_27
def u_0_0_3 : Nat := prismNat% 93000003000
theorem row_0_0_3 : Same (Fold.evaluate 0 3 (all 0) 0 30) (u_0_0_3:Int) :=
  carry (k:=3) prefix_r0_0_3_27 (by decide +kernel)
#print axioms row_0_0_3
end
end Thomson.Prism.Route.Fold.U
