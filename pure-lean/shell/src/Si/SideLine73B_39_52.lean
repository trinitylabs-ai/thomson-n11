import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_39_52 : List Nat := [prismNat% 73000000120039,prismNat% 73000000120040,prismNat% 73000000120041,prismNat% 73000000120042,prismNat% 73000000120043,prismNat% 73000000120044,prismNat% 73000000120045,prismNat% 73000000120046,prismNat% 73000000120047,prismNat% 73000000120048,prismNat% 73000000120049,prismNat% 73000000120050,prismNat% 73000000120051]
def row1_39_52 : List Nat := [prismNat% 73000000130039,prismNat% 73000000130040,prismNat% 73000000130041,prismNat% 73000000130042,prismNat% 73000000130043,prismNat% 73000000130044,prismNat% 73000000130045,prismNat% 73000000130046,prismNat% 73000000130047,prismNat% 73000000130048,prismNat% 73000000130049,prismNat% 73000000130050,prismNat% 73000000130051]
def row2_39_52 : List Nat := [prismNat% 73000000140039,prismNat% 73000000140040,prismNat% 73000000140041,prismNat% 73000000140042,prismNat% 73000000140043,prismNat% 73000000140044,prismNat% 73000000140045,prismNat% 73000000140046,prismNat% 73000000140047,prismNat% 73000000140048,prismNat% 73000000140049,prismNat% 73000000140050,prismNat% 73000000140051]
def row3_39_52 : List Nat := [prismNat% 73000000150039,prismNat% 73000000150040,prismNat% 73000000150041,prismNat% 73000000150042,prismNat% 73000000150043,prismNat% 73000000150044,prismNat% 73000000150045,prismNat% 73000000150046,prismNat% 73000000150047,prismNat% 73000000150048,prismNat% 73000000150049,prismNat% 73000000150050,prismNat% 73000000150051]
theorem fit0_39_52 : aligned core mask0 row0_39_52 row0_39_52 = true := by decide +kernel
#print axioms fit0_39_52
theorem fit1_39_52 : aligned core mask1 row0_39_52 row1_39_52 = true := by decide +kernel
#print axioms fit1_39_52
theorem fit2_39_52 : aligned core mask2 row0_39_52 row2_39_52 = true := by decide +kernel
#print axioms fit2_39_52
theorem fit3_39_52 : aligned core mask3 row0_39_52 row3_39_52 = true := by decide +kernel
#print axioms fit3_39_52
end
end Thomson.Prism.Route.Spin42.After73B
