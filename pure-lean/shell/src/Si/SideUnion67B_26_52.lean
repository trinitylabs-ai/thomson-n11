import SideLine67B_26_39
import SideLine67B_39_52
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_26_52 := row0_26_39 ++ row0_39_52
def row1_26_52 := row1_26_39 ++ row1_39_52
def row2_26_52 := row2_26_39 ++ row2_39_52
def row3_26_52 := row3_26_39 ++ row3_39_52
theorem fit0_26_52 : aligned core mask0 row0_26_52 row0_26_52 = true := join fit0_26_39 fit0_39_52
#print axioms fit0_26_52
theorem fit1_26_52 : aligned core mask1 row0_26_52 row1_26_52 = true := join fit1_26_39 fit1_39_52
#print axioms fit1_26_52
theorem fit2_26_52 : aligned core mask2 row0_26_52 row2_26_52 = true := join fit2_26_39 fit2_39_52
#print axioms fit2_26_52
theorem fit3_26_52 : aligned core mask3 row0_26_52 row3_26_52 = true := join fit3_26_39 fit3_39_52
#print axioms fit3_26_52
end
end Thomson.Prism.Route.Spin42.After67B
