import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_143_156 : List Nat := [prismNat% 67000000120143,prismNat% 67000000120144,prismNat% 67000000120145,prismNat% 67000000120146,prismNat% 67000000120147,prismNat% 67000000120148,prismNat% 67000000120149,prismNat% 67000000120150,prismNat% 67000000120151,prismNat% 67000000120152,prismNat% 67000000120153,prismNat% 67000000120154,prismNat% 67000000120155]
def row1_143_156 : List Nat := [prismNat% 67000000130143,prismNat% 67000000130144,prismNat% 67000000130145,prismNat% 67000000130146,prismNat% 67000000130147,prismNat% 67000000130148,prismNat% 67000000130149,prismNat% 67000000130150,prismNat% 67000000130151,prismNat% 67000000130152,prismNat% 67000000130153,prismNat% 67000000130154,prismNat% 67000000130155]
def row2_143_156 : List Nat := [prismNat% 67000000140143,prismNat% 67000000140144,prismNat% 67000000140145,prismNat% 67000000140146,prismNat% 67000000140147,prismNat% 67000000140148,prismNat% 67000000140149,prismNat% 67000000140150,prismNat% 67000000140151,prismNat% 67000000140152,prismNat% 67000000140153,prismNat% 67000000140154,prismNat% 67000000140155]
def row3_143_156 : List Nat := [prismNat% 67000000150143,prismNat% 67000000150144,prismNat% 67000000150145,prismNat% 67000000150146,prismNat% 67000000150147,prismNat% 67000000150148,prismNat% 67000000150149,prismNat% 67000000150150,prismNat% 67000000150151,prismNat% 67000000150152,prismNat% 67000000150153,prismNat% 67000000150154,prismNat% 67000000150155]
theorem fit0_143_156 : aligned core mask0 row0_143_156 row0_143_156 = true := by decide +kernel
#print axioms fit0_143_156
theorem fit1_143_156 : aligned core mask1 row0_143_156 row1_143_156 = true := by decide +kernel
#print axioms fit1_143_156
theorem fit2_143_156 : aligned core mask2 row0_143_156 row2_143_156 = true := by decide +kernel
#print axioms fit2_143_156
theorem fit3_143_156 : aligned core mask3 row0_143_156 row3_143_156 = true := by decide +kernel
#print axioms fit3_143_156
end
end Thomson.Prism.Route.Spin42.After67B
