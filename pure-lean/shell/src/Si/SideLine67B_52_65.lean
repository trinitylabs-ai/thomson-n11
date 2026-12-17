import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_52_65 : List Nat := [prismNat% 67000000120052,prismNat% 67000000120053,prismNat% 67000000120054,prismNat% 67000000120055,prismNat% 67000000120056,prismNat% 67000000120057,prismNat% 67000000120058,prismNat% 67000000120059,prismNat% 67000000120060,prismNat% 67000000120061,prismNat% 67000000120062,prismNat% 67000000120063,prismNat% 67000000120064]
def row1_52_65 : List Nat := [prismNat% 67000000130052,prismNat% 67000000130053,prismNat% 67000000130054,prismNat% 67000000130055,prismNat% 67000000130056,prismNat% 67000000130057,prismNat% 67000000130058,prismNat% 67000000130059,prismNat% 67000000130060,prismNat% 67000000130061,prismNat% 67000000130062,prismNat% 67000000130063,prismNat% 67000000130064]
def row2_52_65 : List Nat := [prismNat% 67000000140052,prismNat% 67000000140053,prismNat% 67000000140054,prismNat% 67000000140055,prismNat% 67000000140056,prismNat% 67000000140057,prismNat% 67000000140058,prismNat% 67000000140059,prismNat% 67000000140060,prismNat% 67000000140061,prismNat% 67000000140062,prismNat% 67000000140063,prismNat% 67000000140064]
def row3_52_65 : List Nat := [prismNat% 67000000150052,prismNat% 67000000150053,prismNat% 67000000150054,prismNat% 67000000150055,prismNat% 67000000150056,prismNat% 67000000150057,prismNat% 67000000150058,prismNat% 67000000150059,prismNat% 67000000150060,prismNat% 67000000150061,prismNat% 67000000150062,prismNat% 67000000150063,prismNat% 67000000150064]
theorem fit0_52_65 : aligned core mask0 row0_52_65 row0_52_65 = true := by decide +kernel
#print axioms fit0_52_65
theorem fit1_52_65 : aligned core mask1 row0_52_65 row1_52_65 = true := by decide +kernel
#print axioms fit1_52_65
theorem fit2_52_65 : aligned core mask2 row0_52_65 row2_52_65 = true := by decide +kernel
#print axioms fit2_52_65
theorem fit3_52_65 : aligned core mask3 row0_52_65 row3_52_65 = true := by decide +kernel
#print axioms fit3_52_65
end
end Thomson.Prism.Route.Spin42.After67B
