import SideUnion73B_0_26
import SideUnion73B_26_52
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_52 := row0_0_26 ++ row0_26_52
def row1_0_52 := row1_0_26 ++ row1_26_52
def row2_0_52 := row2_0_26 ++ row2_26_52
def row3_0_52 := row3_0_26 ++ row3_26_52
theorem fit0_0_52 : aligned core mask0 row0_0_52 row0_0_52 = true := join fit0_0_26 fit0_26_52
#print axioms fit0_0_52
theorem fit1_0_52 : aligned core mask1 row0_0_52 row1_0_52 = true := join fit1_0_26 fit1_26_52
#print axioms fit1_0_52
theorem fit2_0_52 : aligned core mask2 row0_0_52 row2_0_52 = true := join fit2_0_26 fit2_26_52
#print axioms fit2_0_52
theorem fit3_0_52 : aligned core mask3 row0_0_52 row3_0_52 = true := join fit3_0_26 fit3_26_52
#print axioms fit3_0_52
end
end Thomson.Prism.Route.Spin42.After73B
