import SideUnion67B_104_130
import SideUnion67B_130_156
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_104_156 := row0_104_130 ++ row0_130_156
def row1_104_156 := row1_104_130 ++ row1_130_156
def row2_104_156 := row2_104_130 ++ row2_130_156
def row3_104_156 := row3_104_130 ++ row3_130_156
theorem fit0_104_156 : aligned core mask0 row0_104_156 row0_104_156 = true := join fit0_104_130 fit0_130_156
#print axioms fit0_104_156
theorem fit1_104_156 : aligned core mask1 row0_104_156 row1_104_156 = true := join fit1_104_130 fit1_130_156
#print axioms fit1_104_156
theorem fit2_104_156 : aligned core mask2 row0_104_156 row2_104_156 = true := join fit2_104_130 fit2_130_156
#print axioms fit2_104_156
theorem fit3_104_156 : aligned core mask3 row0_104_156 row3_104_156 = true := join fit3_104_130 fit3_130_156
#print axioms fit3_104_156
end
end Thomson.Prism.Route.Spin42.After67B
