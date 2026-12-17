import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_117_130 : List Nat := [prismNat% 67000000080117,prismNat% 67000000080118,prismNat% 67000000080119,prismNat% 67000000080120,prismNat% 67000000080121,prismNat% 67000000080122,prismNat% 67000000080123,prismNat% 67000000080124,prismNat% 67000000080125,prismNat% 67000000080126,prismNat% 67000000080127,prismNat% 67000000080128,prismNat% 67000000080129]
def row1_117_130 : List Nat := [prismNat% 67000000090117,prismNat% 67000000090118,prismNat% 67000000090119,prismNat% 67000000090120,prismNat% 67000000090121,prismNat% 67000000090122,prismNat% 67000000090123,prismNat% 67000000090124,prismNat% 67000000090125,prismNat% 67000000090126,prismNat% 67000000090127,prismNat% 67000000090128,prismNat% 67000000090129]
def row2_117_130 : List Nat := [prismNat% 67000000100117,prismNat% 67000000100118,prismNat% 67000000100119,prismNat% 67000000100120,prismNat% 67000000100121,prismNat% 67000000100122,prismNat% 67000000100123,prismNat% 67000000100124,prismNat% 67000000100125,prismNat% 67000000100126,prismNat% 67000000100127,prismNat% 67000000100128,prismNat% 67000000100129]
def row3_117_130 : List Nat := [prismNat% 67000000110117,prismNat% 67000000110118,prismNat% 67000000110119,prismNat% 67000000110120,prismNat% 67000000110121,prismNat% 67000000110122,prismNat% 67000000110123,prismNat% 67000000110124,prismNat% 67000000110125,prismNat% 67000000110126,prismNat% 67000000110127,prismNat% 67000000110128,prismNat% 67000000110129]
theorem fit0_117_130 : aligned core mask0 row0_117_130 row0_117_130 = true := by decide +kernel
#print axioms fit0_117_130
theorem fit1_117_130 : aligned core mask1 row0_117_130 row1_117_130 = true := by decide +kernel
#print axioms fit1_117_130
theorem fit2_117_130 : aligned core mask2 row0_117_130 row2_117_130 = true := by decide +kernel
#print axioms fit2_117_130
theorem fit3_117_130 : aligned core mask3 row0_117_130 row3_117_130 = true := by decide +kernel
#print axioms fit3_117_130
end
end Thomson.Prism.Route.Spin42.After67
