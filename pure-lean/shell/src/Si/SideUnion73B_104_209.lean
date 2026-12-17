import SideUnion73B_104_156
import SideUnion73B_156_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_104_209 := row0_104_156 ++ row0_156_209
def row1_104_209 := row1_104_156 ++ row1_156_209
def row2_104_209 := row2_104_156 ++ row2_156_209
def row3_104_209 := row3_104_156 ++ row3_156_209
theorem fit0_104_209 : aligned core mask0 row0_104_209 row0_104_209 = true := join fit0_104_156 fit0_156_209
#print axioms fit0_104_209
theorem fit1_104_209 : aligned core mask1 row0_104_209 row1_104_209 = true := join fit1_104_156 fit1_156_209
#print axioms fit1_104_209
theorem fit2_104_209 : aligned core mask2 row0_104_209 row2_104_209 = true := join fit2_104_156 fit2_156_209
#print axioms fit2_104_209
theorem fit3_104_209 : aligned core mask3 row0_104_209 row3_104_209 = true := join fit3_104_156 fit3_156_209
#print axioms fit3_104_209
end
end Thomson.Prism.Route.Spin42.After73B
