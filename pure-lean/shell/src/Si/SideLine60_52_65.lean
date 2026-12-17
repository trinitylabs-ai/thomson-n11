import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_52_65 : List Nat := [prismNat% 60000000080052,prismNat% 60000000080053,prismNat% 60000000080054,prismNat% 60000000080055,prismNat% 60000000080056,prismNat% 60000000080057,prismNat% 60000000080058,prismNat% 60000000080059,prismNat% 60000000080060,prismNat% 60000000080061,prismNat% 60000000080062,prismNat% 60000000080063,prismNat% 60000000080064]
def row1_52_65 : List Nat := [prismNat% 60000000090052,prismNat% 60000000090053,prismNat% 60000000090054,prismNat% 60000000090055,prismNat% 60000000090056,prismNat% 60000000090057,prismNat% 60000000090058,prismNat% 60000000090059,prismNat% 60000000090060,prismNat% 60000000090061,prismNat% 60000000090062,prismNat% 60000000090063,prismNat% 60000000090064]
def row2_52_65 : List Nat := [prismNat% 60000000100052,prismNat% 60000000100053,prismNat% 60000000100054,prismNat% 60000000100055,prismNat% 60000000100056,prismNat% 60000000100057,prismNat% 60000000100058,prismNat% 60000000100059,prismNat% 60000000100060,prismNat% 60000000100061,prismNat% 60000000100062,prismNat% 60000000100063,prismNat% 60000000100064]
def row3_52_65 : List Nat := [prismNat% 60000000110052,prismNat% 60000000110053,prismNat% 60000000110054,prismNat% 60000000110055,prismNat% 60000000110056,prismNat% 60000000110057,prismNat% 60000000110058,prismNat% 60000000110059,prismNat% 60000000110060,prismNat% 60000000110061,prismNat% 60000000110062,prismNat% 60000000110063,prismNat% 60000000110064]
theorem fit0_52_65 : aligned core mask0 row0_52_65 row0_52_65 = true := by decide +kernel
#print axioms fit0_52_65
theorem fit1_52_65 : aligned core mask1 row0_52_65 row1_52_65 = true := by decide +kernel
#print axioms fit1_52_65
theorem fit2_52_65 : aligned core mask2 row0_52_65 row2_52_65 = true := by decide +kernel
#print axioms fit2_52_65
theorem fit3_52_65 : aligned core mask3 row0_52_65 row3_52_65 = true := by decide +kernel
#print axioms fit3_52_65
end
end Thomson.Prism.Route.Spin42.After60
