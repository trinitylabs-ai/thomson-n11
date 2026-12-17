import SideLine73B_182_195
import SideLine73B_195_209
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_182_209 := row0_182_195 ++ row0_195_209
def row1_182_209 := row1_182_195 ++ row1_195_209
def row2_182_209 := row2_182_195 ++ row2_195_209
def row3_182_209 := row3_182_195 ++ row3_195_209
theorem fit0_182_209 : aligned core mask0 row0_182_209 row0_182_209 = true := join fit0_182_195 fit0_195_209
#print axioms fit0_182_209
theorem fit1_182_209 : aligned core mask1 row0_182_209 row1_182_209 = true := join fit1_182_195 fit1_195_209
#print axioms fit1_182_209
theorem fit2_182_209 : aligned core mask2 row0_182_209 row2_182_209 = true := join fit2_182_195 fit2_195_209
#print axioms fit2_182_209
theorem fit3_182_209 : aligned core mask3 row0_182_209 row3_182_209 = true := join fit3_182_195 fit3_195_209
#print axioms fit3_182_209
end
end Thomson.Prism.Route.Spin42.After73B
