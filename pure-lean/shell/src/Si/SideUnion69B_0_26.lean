import SideLine69B_0_13
import SideLine69B_13_26
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_26 := row0_0_13 ++ row0_13_26
def row1_0_26 := row1_0_13 ++ row1_13_26
def row2_0_26 := row2_0_13 ++ row2_13_26
def row3_0_26 := row3_0_13 ++ row3_13_26
theorem fit0_0_26 : aligned core mask0 row0_0_26 row0_0_26 = true := join fit0_0_13 fit0_13_26
#print axioms fit0_0_26
theorem fit1_0_26 : aligned core mask1 row0_0_26 row1_0_26 = true := join fit1_0_13 fit1_13_26
#print axioms fit1_0_26
theorem fit2_0_26 : aligned core mask2 row0_0_26 row2_0_26 = true := join fit2_0_13 fit2_13_26
#print axioms fit2_0_26
theorem fit3_0_26 : aligned core mask3 row0_0_26 row3_0_26 = true := join fit3_0_13 fit3_13_26
#print axioms fit3_0_26
end
end Thomson.Prism.Route.Spin42.After69B
