import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_195_209 : List Nat := [prismNat% 64000000080195,prismNat% 64000000080196,prismNat% 64000000080197,prismNat% 64000000080198,prismNat% 64000000080199,prismNat% 64000000080200,prismNat% 64000000080201,prismNat% 64000000080202,prismNat% 64000000080203,prismNat% 64000000080204,prismNat% 64000000080205,prismNat% 64000000080206,prismNat% 64000000080207,prismNat% 64000000080208]
def row1_195_209 : List Nat := [prismNat% 64000000090195,prismNat% 64000000090196,prismNat% 64000000090197,prismNat% 64000000090198,prismNat% 64000000090199,prismNat% 64000000090200,prismNat% 64000000090201,prismNat% 64000000090202,prismNat% 64000000090203,prismNat% 64000000090204,prismNat% 64000000090205,prismNat% 64000000090206,prismNat% 64000000090207,prismNat% 64000000090208]
def row2_195_209 : List Nat := [prismNat% 64000000100195,prismNat% 64000000100196,prismNat% 64000000100197,prismNat% 64000000100198,prismNat% 64000000100199,prismNat% 64000000100200,prismNat% 64000000100201,prismNat% 64000000100202,prismNat% 64000000100203,prismNat% 64000000100204,prismNat% 64000000100205,prismNat% 64000000100206,prismNat% 64000000100207,prismNat% 64000000100208]
def row3_195_209 : List Nat := [prismNat% 64000000110195,prismNat% 64000000110196,prismNat% 64000000110197,prismNat% 64000000110198,prismNat% 64000000110199,prismNat% 64000000110200,prismNat% 64000000110201,prismNat% 64000000110202,prismNat% 64000000110203,prismNat% 64000000110204,prismNat% 64000000110205,prismNat% 64000000110206,prismNat% 64000000110207,prismNat% 64000000110208]
theorem fit0_195_209 : aligned core mask0 row0_195_209 row0_195_209 = true := by decide +kernel
#print axioms fit0_195_209
theorem fit1_195_209 : aligned core mask1 row0_195_209 row1_195_209 = true := by decide +kernel
#print axioms fit1_195_209
theorem fit2_195_209 : aligned core mask2 row0_195_209 row2_195_209 = true := by decide +kernel
#print axioms fit2_195_209
theorem fit3_195_209 : aligned core mask3 row0_195_209 row3_195_209 = true := by decide +kernel
#print axioms fit3_195_209
end
end Thomson.Prism.Route.Spin42.After64
