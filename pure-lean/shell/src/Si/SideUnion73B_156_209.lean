import SideUnion73B_156_182
import SideUnion73B_182_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_156_209 := row0_156_182 ++ row0_182_209
def row1_156_209 := row1_156_182 ++ row1_182_209
def row2_156_209 := row2_156_182 ++ row2_182_209
def row3_156_209 := row3_156_182 ++ row3_182_209
theorem fit0_156_209 : aligned core mask0 row0_156_209 row0_156_209 = true := join fit0_156_182 fit0_182_209
#print axioms fit0_156_209
theorem fit1_156_209 : aligned core mask1 row0_156_209 row1_156_209 = true := join fit1_156_182 fit1_182_209
#print axioms fit1_156_209
theorem fit2_156_209 : aligned core mask2 row0_156_209 row2_156_209 = true := join fit2_156_182 fit2_182_209
#print axioms fit2_156_209
theorem fit3_156_209 : aligned core mask3 row0_156_209 row3_156_209 = true := join fit3_156_182 fit3_182_209
#print axioms fit3_156_209
end
end Thomson.Prism.Route.Spin42.After73B
