import SideLine73B_52_65
import SideLine73B_65_78
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_52_78 := row0_52_65 ++ row0_65_78
def row1_52_78 := row1_52_65 ++ row1_65_78
def row2_52_78 := row2_52_65 ++ row2_65_78
def row3_52_78 := row3_52_65 ++ row3_65_78
theorem fit0_52_78 : aligned core mask0 row0_52_78 row0_52_78 = true := join fit0_52_65 fit0_65_78
#print axioms fit0_52_78
theorem fit1_52_78 : aligned core mask1 row0_52_78 row1_52_78 = true := join fit1_52_65 fit1_65_78
#print axioms fit1_52_78
theorem fit2_52_78 : aligned core mask2 row0_52_78 row2_52_78 = true := join fit2_52_65 fit2_65_78
#print axioms fit2_52_78
theorem fit3_52_78 : aligned core mask3 row0_52_78 row3_52_78 = true := join fit3_52_65 fit3_65_78
#print axioms fit3_52_78
end
end Thomson.Prism.Route.Spin42.After73B
