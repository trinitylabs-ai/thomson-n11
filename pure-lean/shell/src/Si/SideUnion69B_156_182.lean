import SideLine69B_156_169
import SideLine69B_169_182
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_156_182 := row0_156_169 ++ row0_169_182
def row1_156_182 := row1_156_169 ++ row1_169_182
def row2_156_182 := row2_156_169 ++ row2_169_182
def row3_156_182 := row3_156_169 ++ row3_169_182
theorem fit0_156_182 : aligned core mask0 row0_156_182 row0_156_182 = true := join fit0_156_169 fit0_169_182
#print axioms fit0_156_182
theorem fit1_156_182 : aligned core mask1 row0_156_182 row1_156_182 = true := join fit1_156_169 fit1_169_182
#print axioms fit1_156_182
theorem fit2_156_182 : aligned core mask2 row0_156_182 row2_156_182 = true := join fit2_156_169 fit2_169_182
#print axioms fit2_156_182
theorem fit3_156_182 : aligned core mask3 row0_156_182 row3_156_182 = true := join fit3_156_169 fit3_169_182
#print axioms fit3_156_182
end
end Thomson.Prism.Route.Spin42.After69B
