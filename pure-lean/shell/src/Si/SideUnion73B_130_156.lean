import SideLine73B_130_143
import SideLine73B_143_156
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_130_156 := row0_130_143 ++ row0_143_156
def row1_130_156 := row1_130_143 ++ row1_143_156
def row2_130_156 := row2_130_143 ++ row2_143_156
def row3_130_156 := row3_130_143 ++ row3_143_156
theorem fit0_130_156 : aligned core mask0 row0_130_156 row0_130_156 = true := join fit0_130_143 fit0_143_156
#print axioms fit0_130_156
theorem fit1_130_156 : aligned core mask1 row0_130_156 row1_130_156 = true := join fit1_130_143 fit1_143_156
#print axioms fit1_130_156
theorem fit2_130_156 : aligned core mask2 row0_130_156 row2_130_156 = true := join fit2_130_143 fit2_143_156
#print axioms fit2_130_156
theorem fit3_130_156 : aligned core mask3 row0_130_156 row3_130_156 = true := join fit3_130_143 fit3_143_156
#print axioms fit3_130_156
end
end Thomson.Prism.Route.Spin42.After73B
