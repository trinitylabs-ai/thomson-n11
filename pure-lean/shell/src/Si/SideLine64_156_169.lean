import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_156_169 : List Nat := [prismNat% 64000000080156,prismNat% 64000000080157,prismNat% 64000000080158,prismNat% 64000000080159,prismNat% 64000000080160,prismNat% 64000000080161,prismNat% 64000000080162,prismNat% 64000000080163,prismNat% 64000000080164,prismNat% 64000000080165,prismNat% 64000000080166,prismNat% 64000000080167,prismNat% 64000000080168]
def row1_156_169 : List Nat := [prismNat% 64000000090156,prismNat% 64000000090157,prismNat% 64000000090158,prismNat% 64000000090159,prismNat% 64000000090160,prismNat% 64000000090161,prismNat% 64000000090162,prismNat% 64000000090163,prismNat% 64000000090164,prismNat% 64000000090165,prismNat% 64000000090166,prismNat% 64000000090167,prismNat% 64000000090168]
def row2_156_169 : List Nat := [prismNat% 64000000100156,prismNat% 64000000100157,prismNat% 64000000100158,prismNat% 64000000100159,prismNat% 64000000100160,prismNat% 64000000100161,prismNat% 64000000100162,prismNat% 64000000100163,prismNat% 64000000100164,prismNat% 64000000100165,prismNat% 64000000100166,prismNat% 64000000100167,prismNat% 64000000100168]
def row3_156_169 : List Nat := [prismNat% 64000000110156,prismNat% 64000000110157,prismNat% 64000000110158,prismNat% 64000000110159,prismNat% 64000000110160,prismNat% 64000000110161,prismNat% 64000000110162,prismNat% 64000000110163,prismNat% 64000000110164,prismNat% 64000000110165,prismNat% 64000000110166,prismNat% 64000000110167,prismNat% 64000000110168]
theorem fit0_156_169 : aligned core mask0 row0_156_169 row0_156_169 = true := by decide +kernel
#print axioms fit0_156_169
theorem fit1_156_169 : aligned core mask1 row0_156_169 row1_156_169 = true := by decide +kernel
#print axioms fit1_156_169
theorem fit2_156_169 : aligned core mask2 row0_156_169 row2_156_169 = true := by decide +kernel
#print axioms fit2_156_169
theorem fit3_156_169 : aligned core mask3 row0_156_169 row3_156_169 = true := by decide +kernel
#print axioms fit3_156_169
end
end Thomson.Prism.Route.Spin42.After64
