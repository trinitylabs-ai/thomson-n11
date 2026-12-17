import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_39_52 : List Nat := [prismNat% 67000000120039,prismNat% 67000000120040,prismNat% 67000000120041,prismNat% 67000000120042,prismNat% 67000000120043,prismNat% 67000000120044,prismNat% 67000000120045,prismNat% 67000000120046,prismNat% 67000000120047,prismNat% 67000000120048,prismNat% 67000000120049,prismNat% 67000000120050,prismNat% 67000000120051]
def row1_39_52 : List Nat := [prismNat% 67000000130039,prismNat% 67000000130040,prismNat% 67000000130041,prismNat% 67000000130042,prismNat% 67000000130043,prismNat% 67000000130044,prismNat% 67000000130045,prismNat% 67000000130046,prismNat% 67000000130047,prismNat% 67000000130048,prismNat% 67000000130049,prismNat% 67000000130050,prismNat% 67000000130051]
def row2_39_52 : List Nat := [prismNat% 67000000140039,prismNat% 67000000140040,prismNat% 67000000140041,prismNat% 67000000140042,prismNat% 67000000140043,prismNat% 67000000140044,prismNat% 67000000140045,prismNat% 67000000140046,prismNat% 67000000140047,prismNat% 67000000140048,prismNat% 67000000140049,prismNat% 67000000140050,prismNat% 67000000140051]
def row3_39_52 : List Nat := [prismNat% 67000000150039,prismNat% 67000000150040,prismNat% 67000000150041,prismNat% 67000000150042,prismNat% 67000000150043,prismNat% 67000000150044,prismNat% 67000000150045,prismNat% 67000000150046,prismNat% 67000000150047,prismNat% 67000000150048,prismNat% 67000000150049,prismNat% 67000000150050,prismNat% 67000000150051]
theorem fit0_39_52 : aligned core mask0 row0_39_52 row0_39_52 = true := by decide +kernel
#print axioms fit0_39_52
theorem fit1_39_52 : aligned core mask1 row0_39_52 row1_39_52 = true := by decide +kernel
#print axioms fit1_39_52
theorem fit2_39_52 : aligned core mask2 row0_39_52 row2_39_52 = true := by decide +kernel
#print axioms fit2_39_52
theorem fit3_39_52 : aligned core mask3 row0_39_52 row3_39_52 = true := by decide +kernel
#print axioms fit3_39_52
end
end Thomson.Prism.Route.Spin42.After67B
