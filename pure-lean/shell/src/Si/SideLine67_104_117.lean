import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_104_117 : List Nat := [prismNat% 67000000080104,prismNat% 67000000080105,prismNat% 67000000080106,prismNat% 67000000080107,prismNat% 67000000080108,prismNat% 67000000080109,prismNat% 67000000080110,prismNat% 67000000080111,prismNat% 67000000080112,prismNat% 67000000080113,prismNat% 67000000080114,prismNat% 67000000080115,prismNat% 67000000080116]
def row1_104_117 : List Nat := [prismNat% 67000000090104,prismNat% 67000000090105,prismNat% 67000000090106,prismNat% 67000000090107,prismNat% 67000000090108,prismNat% 67000000090109,prismNat% 67000000090110,prismNat% 67000000090111,prismNat% 67000000090112,prismNat% 67000000090113,prismNat% 67000000090114,prismNat% 67000000090115,prismNat% 67000000090116]
def row2_104_117 : List Nat := [prismNat% 67000000100104,prismNat% 67000000100105,prismNat% 67000000100106,prismNat% 67000000100107,prismNat% 67000000100108,prismNat% 67000000100109,prismNat% 67000000100110,prismNat% 67000000100111,prismNat% 67000000100112,prismNat% 67000000100113,prismNat% 67000000100114,prismNat% 67000000100115,prismNat% 67000000100116]
def row3_104_117 : List Nat := [prismNat% 67000000110104,prismNat% 67000000110105,prismNat% 67000000110106,prismNat% 67000000110107,prismNat% 67000000110108,prismNat% 67000000110109,prismNat% 67000000110110,prismNat% 67000000110111,prismNat% 67000000110112,prismNat% 67000000110113,prismNat% 67000000110114,prismNat% 67000000110115,prismNat% 67000000110116]
theorem fit0_104_117 : aligned core mask0 row0_104_117 row0_104_117 = true := by decide +kernel
#print axioms fit0_104_117
theorem fit1_104_117 : aligned core mask1 row0_104_117 row1_104_117 = true := by decide +kernel
#print axioms fit1_104_117
theorem fit2_104_117 : aligned core mask2 row0_104_117 row2_104_117 = true := by decide +kernel
#print axioms fit2_104_117
theorem fit3_104_117 : aligned core mask3 row0_104_117 row3_104_117 = true := by decide +kernel
#print axioms fit3_104_117
end
end Thomson.Prism.Route.Spin42.After67
