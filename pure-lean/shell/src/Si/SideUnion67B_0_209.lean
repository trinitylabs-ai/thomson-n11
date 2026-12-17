import SideUnion67B_0_104
import SideUnion67B_104_209
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_209 := row0_0_104 ++ row0_104_209
def row1_0_209 := row1_0_104 ++ row1_104_209
def row2_0_209 := row2_0_104 ++ row2_104_209
def row3_0_209 := row3_0_104 ++ row3_104_209
theorem fit0_0_209 : aligned core mask0 row0_0_209 row0_0_209 = true := join fit0_0_104 fit0_104_209
#print axioms fit0_0_209
theorem fit1_0_209 : aligned core mask1 row0_0_209 row1_0_209 = true := join fit1_0_104 fit1_104_209
#print axioms fit1_0_209
theorem fit2_0_209 : aligned core mask2 row0_0_209 row2_0_209 = true := join fit2_0_104 fit2_104_209
#print axioms fit2_0_209
theorem fit3_0_209 : aligned core mask3 row0_0_209 row3_0_209 = true := join fit3_0_104 fit3_104_209
#print axioms fit3_0_209
end
end Thomson.Prism.Route.Spin42.After67B
