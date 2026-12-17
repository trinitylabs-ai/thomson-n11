import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_130_143 : List Nat := [prismNat% 69000000080130,prismNat% 69000000080131,prismNat% 69000000080132,prismNat% 69000000080133,prismNat% 69000000080134,prismNat% 69000000080135,prismNat% 69000000080136,prismNat% 69000000080137,prismNat% 69000000080138,prismNat% 69000000080139,prismNat% 69000000080140,prismNat% 69000000080141,prismNat% 69000000080142]
def row1_130_143 : List Nat := [prismNat% 69000000090130,prismNat% 69000000090131,prismNat% 69000000090132,prismNat% 69000000090133,prismNat% 69000000090134,prismNat% 69000000090135,prismNat% 69000000090136,prismNat% 69000000090137,prismNat% 69000000090138,prismNat% 69000000090139,prismNat% 69000000090140,prismNat% 69000000090141,prismNat% 69000000090142]
def row2_130_143 : List Nat := [prismNat% 69000000100130,prismNat% 69000000100131,prismNat% 69000000100132,prismNat% 69000000100133,prismNat% 69000000100134,prismNat% 69000000100135,prismNat% 69000000100136,prismNat% 69000000100137,prismNat% 69000000100138,prismNat% 69000000100139,prismNat% 69000000100140,prismNat% 69000000100141,prismNat% 69000000100142]
def row3_130_143 : List Nat := [prismNat% 69000000110130,prismNat% 69000000110131,prismNat% 69000000110132,prismNat% 69000000110133,prismNat% 69000000110134,prismNat% 69000000110135,prismNat% 69000000110136,prismNat% 69000000110137,prismNat% 69000000110138,prismNat% 69000000110139,prismNat% 69000000110140,prismNat% 69000000110141,prismNat% 69000000110142]
theorem fit0_130_143 : aligned core mask0 row0_130_143 row0_130_143 = true := by decide +kernel
#print axioms fit0_130_143
theorem fit1_130_143 : aligned core mask1 row0_130_143 row1_130_143 = true := by decide +kernel
#print axioms fit1_130_143
theorem fit2_130_143 : aligned core mask2 row0_130_143 row2_130_143 = true := by decide +kernel
#print axioms fit2_130_143
theorem fit3_130_143 : aligned core mask3 row0_130_143 row3_130_143 = true := by decide +kernel
#print axioms fit3_130_143
end
end Thomson.Prism.Route.Spin42.After69
