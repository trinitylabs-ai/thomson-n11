import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_169_182 : List Nat := [prismNat% 69000000120169,prismNat% 69000000120170,prismNat% 69000000120171,prismNat% 69000000120172,prismNat% 69000000120173,prismNat% 69000000120174,prismNat% 69000000120175,prismNat% 69000000120176,prismNat% 69000000120177,prismNat% 69000000120178,prismNat% 69000000120179,prismNat% 69000000120180,prismNat% 69000000120181]
def row1_169_182 : List Nat := [prismNat% 69000000130169,prismNat% 69000000130170,prismNat% 69000000130171,prismNat% 69000000130172,prismNat% 69000000130173,prismNat% 69000000130174,prismNat% 69000000130175,prismNat% 69000000130176,prismNat% 69000000130177,prismNat% 69000000130178,prismNat% 69000000130179,prismNat% 69000000130180,prismNat% 69000000130181]
def row2_169_182 : List Nat := [prismNat% 69000000140169,prismNat% 69000000140170,prismNat% 69000000140171,prismNat% 69000000140172,prismNat% 69000000140173,prismNat% 69000000140174,prismNat% 69000000140175,prismNat% 69000000140176,prismNat% 69000000140177,prismNat% 69000000140178,prismNat% 69000000140179,prismNat% 69000000140180,prismNat% 69000000140181]
def row3_169_182 : List Nat := [prismNat% 69000000150169,prismNat% 69000000150170,prismNat% 69000000150171,prismNat% 69000000150172,prismNat% 69000000150173,prismNat% 69000000150174,prismNat% 69000000150175,prismNat% 69000000150176,prismNat% 69000000150177,prismNat% 69000000150178,prismNat% 69000000150179,prismNat% 69000000150180,prismNat% 69000000150181]
theorem fit0_169_182 : aligned core mask0 row0_169_182 row0_169_182 = true := by decide +kernel
#print axioms fit0_169_182
theorem fit1_169_182 : aligned core mask1 row0_169_182 row1_169_182 = true := by decide +kernel
#print axioms fit1_169_182
theorem fit2_169_182 : aligned core mask2 row0_169_182 row2_169_182 = true := by decide +kernel
#print axioms fit2_169_182
theorem fit3_169_182 : aligned core mask3 row0_169_182 row3_169_182 = true := by decide +kernel
#print axioms fit3_169_182
end
end Thomson.Prism.Route.Spin42.After69B
