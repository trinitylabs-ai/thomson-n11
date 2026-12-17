import PrismCarry
import PrismLiteral
import EarlyJetPrice74Data
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6400000
def amount_r1_0_1_20 : Nat := prismNat% 121000101020
theorem prefix_r1_0_1_20 : Same (Fold.evaluate 0 1 (all 1) 0 20) (amount_r1_0_1_20:Int) :=
  pack_ok (by decide +kernel)
#print axioms prefix_r1_0_1_20
def amount_r1_0_1_27 : Nat := prismNat% 121000101027
theorem prefix_r1_0_1_27 : Same (Fold.evaluate 0 1 (all 1) 0 27) (amount_r1_0_1_27:Int) :=
  carry (k:=7) prefix_r1_0_1_20 (by decide +kernel)
#print axioms prefix_r1_0_1_27
def u_1_0_1 : Nat := prismNat% 93000101000
theorem row_1_0_1 : Same (Fold.evaluate 0 1 (all 1) 0 30) (u_1_0_1:Int) :=
  carry (k:=3) prefix_r1_0_1_27 (by decide +kernel)
#print axioms row_1_0_1
end
end Thomson.Prism.Route.Fold.U
