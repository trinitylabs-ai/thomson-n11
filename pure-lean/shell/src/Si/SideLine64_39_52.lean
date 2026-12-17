import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_39_52 : List Nat := [prismNat% 64000000080039,prismNat% 64000000080040,prismNat% 64000000080041,prismNat% 64000000080042,prismNat% 64000000080043,prismNat% 64000000080044,prismNat% 64000000080045,prismNat% 64000000080046,prismNat% 64000000080047,prismNat% 64000000080048,prismNat% 64000000080049,prismNat% 64000000080050,prismNat% 64000000080051]
def row1_39_52 : List Nat := [prismNat% 64000000090039,prismNat% 64000000090040,prismNat% 64000000090041,prismNat% 64000000090042,prismNat% 64000000090043,prismNat% 64000000090044,prismNat% 64000000090045,prismNat% 64000000090046,prismNat% 64000000090047,prismNat% 64000000090048,prismNat% 64000000090049,prismNat% 64000000090050,prismNat% 64000000090051]
def row2_39_52 : List Nat := [prismNat% 64000000100039,prismNat% 64000000100040,prismNat% 64000000100041,prismNat% 64000000100042,prismNat% 64000000100043,prismNat% 64000000100044,prismNat% 64000000100045,prismNat% 64000000100046,prismNat% 64000000100047,prismNat% 64000000100048,prismNat% 64000000100049,prismNat% 64000000100050,prismNat% 64000000100051]
def row3_39_52 : List Nat := [prismNat% 64000000110039,prismNat% 64000000110040,prismNat% 64000000110041,prismNat% 64000000110042,prismNat% 64000000110043,prismNat% 64000000110044,prismNat% 64000000110045,prismNat% 64000000110046,prismNat% 64000000110047,prismNat% 64000000110048,prismNat% 64000000110049,prismNat% 64000000110050,prismNat% 64000000110051]
theorem fit0_39_52 : aligned core mask0 row0_39_52 row0_39_52 = true := by decide +kernel
#print axioms fit0_39_52
theorem fit1_39_52 : aligned core mask1 row0_39_52 row1_39_52 = true := by decide +kernel
#print axioms fit1_39_52
theorem fit2_39_52 : aligned core mask2 row0_39_52 row2_39_52 = true := by decide +kernel
#print axioms fit2_39_52
theorem fit3_39_52 : aligned core mask3 row0_39_52 row3_39_52 = true := by decide +kernel
#print axioms fit3_39_52
end
end Thomson.Prism.Route.Spin42.After64
