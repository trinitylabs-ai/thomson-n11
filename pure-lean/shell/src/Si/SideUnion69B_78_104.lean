import SideLine69B_78_91
import SideLine69B_91_104
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_78_104 := row0_78_91 ++ row0_91_104
def row1_78_104 := row1_78_91 ++ row1_91_104
def row2_78_104 := row2_78_91 ++ row2_91_104
def row3_78_104 := row3_78_91 ++ row3_91_104
theorem fit0_78_104 : aligned core mask0 row0_78_104 row0_78_104 = true := join fit0_78_91 fit0_91_104
#print axioms fit0_78_104
theorem fit1_78_104 : aligned core mask1 row0_78_104 row1_78_104 = true := join fit1_78_91 fit1_91_104
#print axioms fit1_78_104
theorem fit2_78_104 : aligned core mask2 row0_78_104 row2_78_104 = true := join fit2_78_91 fit2_91_104
#print axioms fit2_78_104
theorem fit3_78_104 : aligned core mask3 row0_78_104 row3_78_104 = true := join fit3_78_91 fit3_91_104
#print axioms fit3_78_104
end
end Thomson.Prism.Route.Spin42.After69B
