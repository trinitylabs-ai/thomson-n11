import SideUnion67B_52_78
import SideUnion67B_78_104
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_52_104 := row0_52_78 ++ row0_78_104
def row1_52_104 := row1_52_78 ++ row1_78_104
def row2_52_104 := row2_52_78 ++ row2_78_104
def row3_52_104 := row3_52_78 ++ row3_78_104
theorem fit0_52_104 : aligned core mask0 row0_52_104 row0_52_104 = true := join fit0_52_78 fit0_78_104
#print axioms fit0_52_104
theorem fit1_52_104 : aligned core mask1 row0_52_104 row1_52_104 = true := join fit1_52_78 fit1_78_104
#print axioms fit1_52_104
theorem fit2_52_104 : aligned core mask2 row0_52_104 row2_52_104 = true := join fit2_52_78 fit2_78_104
#print axioms fit2_52_104
theorem fit3_52_104 : aligned core mask3 row0_52_104 row3_52_104 = true := join fit3_52_78 fit3_78_104
#print axioms fit3_52_104
end
end Thomson.Prism.Route.Spin42.After67B
