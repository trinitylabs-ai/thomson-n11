import SideLine73B_104_117
import SideLine73B_117_130
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_104_130 := row0_104_117 ++ row0_117_130
def row1_104_130 := row1_104_117 ++ row1_117_130
def row2_104_130 := row2_104_117 ++ row2_117_130
def row3_104_130 := row3_104_117 ++ row3_117_130
theorem fit0_104_130 : aligned core mask0 row0_104_130 row0_104_130 = true := join fit0_104_117 fit0_117_130
#print axioms fit0_104_130
theorem fit1_104_130 : aligned core mask1 row0_104_130 row1_104_130 = true := join fit1_104_117 fit1_117_130
#print axioms fit1_104_130
theorem fit2_104_130 : aligned core mask2 row0_104_130 row2_104_130 = true := join fit2_104_117 fit2_117_130
#print axioms fit2_104_130
theorem fit3_104_130 : aligned core mask3 row0_104_130 row3_104_130 = true := join fit3_104_117 fit3_117_130
#print axioms fit3_104_130
end
end Thomson.Prism.Route.Spin42.After73B
