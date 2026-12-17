import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_169_182 : List Nat := [prismNat% 60000000080169,prismNat% 60000000080170,prismNat% 60000000080171,prismNat% 60000000080172,prismNat% 60000000080173,prismNat% 60000000080174,prismNat% 60000000080175,prismNat% 60000000080176,prismNat% 60000000080177,prismNat% 60000000080178,prismNat% 60000000080179,prismNat% 60000000080180,prismNat% 60000000080181]
def row1_169_182 : List Nat := [prismNat% 60000000090169,prismNat% 60000000090170,prismNat% 60000000090171,prismNat% 60000000090172,prismNat% 60000000090173,prismNat% 60000000090174,prismNat% 60000000090175,prismNat% 60000000090176,prismNat% 60000000090177,prismNat% 60000000090178,prismNat% 60000000090179,prismNat% 60000000090180,prismNat% 60000000090181]
def row2_169_182 : List Nat := [prismNat% 60000000100169,prismNat% 60000000100170,prismNat% 60000000100171,prismNat% 60000000100172,prismNat% 60000000100173,prismNat% 60000000100174,prismNat% 60000000100175,prismNat% 60000000100176,prismNat% 60000000100177,prismNat% 60000000100178,prismNat% 60000000100179,prismNat% 60000000100180,prismNat% 60000000100181]
def row3_169_182 : List Nat := [prismNat% 60000000110169,prismNat% 60000000110170,prismNat% 60000000110171,prismNat% 60000000110172,prismNat% 60000000110173,prismNat% 60000000110174,prismNat% 60000000110175,prismNat% 60000000110176,prismNat% 60000000110177,prismNat% 60000000110178,prismNat% 60000000110179,prismNat% 60000000110180,prismNat% 60000000110181]
theorem fit0_169_182 : aligned core mask0 row0_169_182 row0_169_182 = true := by decide +kernel
#print axioms fit0_169_182
theorem fit1_169_182 : aligned core mask1 row0_169_182 row1_169_182 = true := by decide +kernel
#print axioms fit1_169_182
theorem fit2_169_182 : aligned core mask2 row0_169_182 row2_169_182 = true := by decide +kernel
#print axioms fit2_169_182
theorem fit3_169_182 : aligned core mask3 row0_169_182 row3_169_182 = true := by decide +kernel
#print axioms fit3_169_182
end
end Thomson.Prism.Route.Spin42.After60
