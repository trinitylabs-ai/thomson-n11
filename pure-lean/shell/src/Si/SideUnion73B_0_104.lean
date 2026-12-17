import SideUnion73B_0_52
import SideUnion73B_52_104
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_104 := row0_0_52 ++ row0_52_104
def row1_0_104 := row1_0_52 ++ row1_52_104
def row2_0_104 := row2_0_52 ++ row2_52_104
def row3_0_104 := row3_0_52 ++ row3_52_104
theorem fit0_0_104 : aligned core mask0 row0_0_104 row0_0_104 = true := join fit0_0_52 fit0_52_104
#print axioms fit0_0_104
theorem fit1_0_104 : aligned core mask1 row0_0_104 row1_0_104 = true := join fit1_0_52 fit1_52_104
#print axioms fit1_0_104
theorem fit2_0_104 : aligned core mask2 row0_0_104 row2_0_104 = true := join fit2_0_52 fit2_52_104
#print axioms fit2_0_104
theorem fit3_0_104 : aligned core mask3 row0_0_104 row3_0_104 = true := join fit3_0_52 fit3_52_104
#print axioms fit3_0_104
end
end Thomson.Prism.Route.Spin42.After73B
