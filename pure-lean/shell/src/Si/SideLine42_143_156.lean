import SideSpinMap42
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_143_156 : List Nat := [prismNat% 42000000080143,prismNat% 42000000080144,prismNat% 42000000080145,prismNat% 42000000080146,prismNat% 42000000080147,prismNat% 42000000080148,prismNat% 42000000080149,prismNat% 42000000080150,prismNat% 42000000080151,prismNat% 42000000080152,prismNat% 42000000080153,prismNat% 42000000080154,prismNat% 42000000080155]
def row1_143_156 : List Nat := [prismNat% 42000000090143,prismNat% 42000000090144,prismNat% 42000000090145,prismNat% 42000000090146,prismNat% 42000000090147,prismNat% 42000000090148,prismNat% 42000000090149,prismNat% 42000000090150,prismNat% 42000000090151,prismNat% 42000000090152,prismNat% 42000000090153,prismNat% 42000000090154,prismNat% 42000000090155]
def row2_143_156 : List Nat := [prismNat% 42000000100143,prismNat% 42000000100144,prismNat% 42000000100145,prismNat% 42000000100146,prismNat% 42000000100147,prismNat% 42000000100148,prismNat% 42000000100149,prismNat% 42000000100150,prismNat% 42000000100151,prismNat% 42000000100152,prismNat% 42000000100153,prismNat% 42000000100154,prismNat% 42000000100155]
def row3_143_156 : List Nat := [prismNat% 42000000110143,prismNat% 42000000110144,prismNat% 42000000110145,prismNat% 42000000110146,prismNat% 42000000110147,prismNat% 42000000110148,prismNat% 42000000110149,prismNat% 42000000110150,prismNat% 42000000110151,prismNat% 42000000110152,prismNat% 42000000110153,prismNat% 42000000110154,prismNat% 42000000110155]
theorem fit0_143_156 : aligned core mask0 row0_143_156 row0_143_156 = true := by decide +kernel
#print axioms fit0_143_156
theorem fit1_143_156 : aligned core mask1 row0_143_156 row1_143_156 = true := by decide +kernel
#print axioms fit1_143_156
theorem fit2_143_156 : aligned core mask2 row0_143_156 row2_143_156 = true := by decide +kernel
#print axioms fit2_143_156
theorem fit3_143_156 : aligned core mask3 row0_143_156 row3_143_156 = true := by decide +kernel
#print axioms fit3_143_156
end
end Thomson.Prism.Route.Spin42
