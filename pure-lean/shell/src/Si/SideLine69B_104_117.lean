import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_104_117 : List Nat := [prismNat% 69000000120104,prismNat% 69000000120105,prismNat% 69000000120106,prismNat% 69000000120107,prismNat% 69000000120108,prismNat% 69000000120109,prismNat% 69000000120110,prismNat% 69000000120111,prismNat% 69000000120112,prismNat% 69000000120113,prismNat% 69000000120114,prismNat% 69000000120115,prismNat% 69000000120116]
def row1_104_117 : List Nat := [prismNat% 69000000130104,prismNat% 69000000130105,prismNat% 69000000130106,prismNat% 69000000130107,prismNat% 69000000130108,prismNat% 69000000130109,prismNat% 69000000130110,prismNat% 69000000130111,prismNat% 69000000130112,prismNat% 69000000130113,prismNat% 69000000130114,prismNat% 69000000130115,prismNat% 69000000130116]
def row2_104_117 : List Nat := [prismNat% 69000000140104,prismNat% 69000000140105,prismNat% 69000000140106,prismNat% 69000000140107,prismNat% 69000000140108,prismNat% 69000000140109,prismNat% 69000000140110,prismNat% 69000000140111,prismNat% 69000000140112,prismNat% 69000000140113,prismNat% 69000000140114,prismNat% 69000000140115,prismNat% 69000000140116]
def row3_104_117 : List Nat := [prismNat% 69000000150104,prismNat% 69000000150105,prismNat% 69000000150106,prismNat% 69000000150107,prismNat% 69000000150108,prismNat% 69000000150109,prismNat% 69000000150110,prismNat% 69000000150111,prismNat% 69000000150112,prismNat% 69000000150113,prismNat% 69000000150114,prismNat% 69000000150115,prismNat% 69000000150116]
theorem fit0_104_117 : aligned core mask0 row0_104_117 row0_104_117 = true := by decide +kernel
#print axioms fit0_104_117
theorem fit1_104_117 : aligned core mask1 row0_104_117 row1_104_117 = true := by decide +kernel
#print axioms fit1_104_117
theorem fit2_104_117 : aligned core mask2 row0_104_117 row2_104_117 = true := by decide +kernel
#print axioms fit2_104_117
theorem fit3_104_117 : aligned core mask3 row0_104_117 row3_104_117 = true := by decide +kernel
#print axioms fit3_104_117
end
end Thomson.Prism.Route.Spin42.After69B
