import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_52_65 : List Nat := [prismNat% 73000000120052,prismNat% 73000000120053,prismNat% 73000000120054,prismNat% 73000000120055,prismNat% 73000000120056,prismNat% 73000000120057,prismNat% 73000000120058,prismNat% 73000000120059,prismNat% 73000000120060,prismNat% 73000000120061,prismNat% 73000000120062,prismNat% 73000000120063,prismNat% 73000000120064]
def row1_52_65 : List Nat := [prismNat% 73000000130052,prismNat% 73000000130053,prismNat% 73000000130054,prismNat% 73000000130055,prismNat% 73000000130056,prismNat% 73000000130057,prismNat% 73000000130058,prismNat% 73000000130059,prismNat% 73000000130060,prismNat% 73000000130061,prismNat% 73000000130062,prismNat% 73000000130063,prismNat% 73000000130064]
def row2_52_65 : List Nat := [prismNat% 73000000140052,prismNat% 73000000140053,prismNat% 73000000140054,prismNat% 73000000140055,prismNat% 73000000140056,prismNat% 73000000140057,prismNat% 73000000140058,prismNat% 73000000140059,prismNat% 73000000140060,prismNat% 73000000140061,prismNat% 73000000140062,prismNat% 73000000140063,prismNat% 73000000140064]
def row3_52_65 : List Nat := [prismNat% 73000000150052,prismNat% 73000000150053,prismNat% 73000000150054,prismNat% 73000000150055,prismNat% 73000000150056,prismNat% 73000000150057,prismNat% 73000000150058,prismNat% 73000000150059,prismNat% 73000000150060,prismNat% 73000000150061,prismNat% 73000000150062,prismNat% 73000000150063,prismNat% 73000000150064]
theorem fit0_52_65 : aligned core mask0 row0_52_65 row0_52_65 = true := by decide +kernel
#print axioms fit0_52_65
theorem fit1_52_65 : aligned core mask1 row0_52_65 row1_52_65 = true := by decide +kernel
#print axioms fit1_52_65
theorem fit2_52_65 : aligned core mask2 row0_52_65 row2_52_65 = true := by decide +kernel
#print axioms fit2_52_65
theorem fit3_52_65 : aligned core mask3 row0_52_65 row3_52_65 = true := by decide +kernel
#print axioms fit3_52_65
end
end Thomson.Prism.Route.Spin42.After73B
