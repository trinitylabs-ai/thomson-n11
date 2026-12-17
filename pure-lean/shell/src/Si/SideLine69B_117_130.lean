import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_117_130 : List Nat := [prismNat% 69000000120117,prismNat% 69000000120118,prismNat% 69000000120119,prismNat% 69000000120120,prismNat% 69000000120121,prismNat% 69000000120122,prismNat% 69000000120123,prismNat% 69000000120124,prismNat% 69000000120125,prismNat% 69000000120126,prismNat% 69000000120127,prismNat% 69000000120128,prismNat% 69000000120129]
def row1_117_130 : List Nat := [prismNat% 69000000130117,prismNat% 69000000130118,prismNat% 69000000130119,prismNat% 69000000130120,prismNat% 69000000130121,prismNat% 69000000130122,prismNat% 69000000130123,prismNat% 69000000130124,prismNat% 69000000130125,prismNat% 69000000130126,prismNat% 69000000130127,prismNat% 69000000130128,prismNat% 69000000130129]
def row2_117_130 : List Nat := [prismNat% 69000000140117,prismNat% 69000000140118,prismNat% 69000000140119,prismNat% 69000000140120,prismNat% 69000000140121,prismNat% 69000000140122,prismNat% 69000000140123,prismNat% 69000000140124,prismNat% 69000000140125,prismNat% 69000000140126,prismNat% 69000000140127,prismNat% 69000000140128,prismNat% 69000000140129]
def row3_117_130 : List Nat := [prismNat% 69000000150117,prismNat% 69000000150118,prismNat% 69000000150119,prismNat% 69000000150120,prismNat% 69000000150121,prismNat% 69000000150122,prismNat% 69000000150123,prismNat% 69000000150124,prismNat% 69000000150125,prismNat% 69000000150126,prismNat% 69000000150127,prismNat% 69000000150128,prismNat% 69000000150129]
theorem fit0_117_130 : aligned core mask0 row0_117_130 row0_117_130 = true := by decide +kernel
#print axioms fit0_117_130
theorem fit1_117_130 : aligned core mask1 row0_117_130 row1_117_130 = true := by decide +kernel
#print axioms fit1_117_130
theorem fit2_117_130 : aligned core mask2 row0_117_130 row2_117_130 = true := by decide +kernel
#print axioms fit2_117_130
theorem fit3_117_130 : aligned core mask3 row0_117_130 row3_117_130 = true := by decide +kernel
#print axioms fit3_117_130
end
end Thomson.Prism.Route.Spin42.After69B
