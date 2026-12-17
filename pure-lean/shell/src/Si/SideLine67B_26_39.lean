import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_26_39 : List Nat := [prismNat% 67000000120026,prismNat% 67000000120027,prismNat% 67000000120028,prismNat% 67000000120029,prismNat% 67000000120030,prismNat% 67000000120031,prismNat% 67000000120032,prismNat% 67000000120033,prismNat% 67000000120034,prismNat% 67000000120035,prismNat% 67000000120036,prismNat% 67000000120037,prismNat% 67000000120038]
def row1_26_39 : List Nat := [prismNat% 67000000130026,prismNat% 67000000130027,prismNat% 67000000130028,prismNat% 67000000130029,prismNat% 67000000130030,prismNat% 67000000130031,prismNat% 67000000130032,prismNat% 67000000130033,prismNat% 67000000130034,prismNat% 67000000130035,prismNat% 67000000130036,prismNat% 67000000130037,prismNat% 67000000130038]
def row2_26_39 : List Nat := [prismNat% 67000000140026,prismNat% 67000000140027,prismNat% 67000000140028,prismNat% 67000000140029,prismNat% 67000000140030,prismNat% 67000000140031,prismNat% 67000000140032,prismNat% 67000000140033,prismNat% 67000000140034,prismNat% 67000000140035,prismNat% 67000000140036,prismNat% 67000000140037,prismNat% 67000000140038]
def row3_26_39 : List Nat := [prismNat% 67000000150026,prismNat% 67000000150027,prismNat% 67000000150028,prismNat% 67000000150029,prismNat% 67000000150030,prismNat% 67000000150031,prismNat% 67000000150032,prismNat% 67000000150033,prismNat% 67000000150034,prismNat% 67000000150035,prismNat% 67000000150036,prismNat% 67000000150037,prismNat% 67000000150038]
theorem fit0_26_39 : aligned core mask0 row0_26_39 row0_26_39 = true := by decide +kernel
#print axioms fit0_26_39
theorem fit1_26_39 : aligned core mask1 row0_26_39 row1_26_39 = true := by decide +kernel
#print axioms fit1_26_39
theorem fit2_26_39 : aligned core mask2 row0_26_39 row2_26_39 = true := by decide +kernel
#print axioms fit2_26_39
theorem fit3_26_39 : aligned core mask3 row0_26_39 row3_26_39 = true := by decide +kernel
#print axioms fit3_26_39
end
end Thomson.Prism.Route.Spin42.After67B
