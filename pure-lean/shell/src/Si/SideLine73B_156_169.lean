import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_156_169 : List Nat := [prismNat% 73000000120156,prismNat% 73000000120157,prismNat% 73000000120158,prismNat% 73000000120159,prismNat% 73000000120160,prismNat% 73000000120161,prismNat% 73000000120162,prismNat% 73000000120163,prismNat% 73000000120164,prismNat% 73000000120165,prismNat% 73000000120166,prismNat% 73000000120167,prismNat% 73000000120168]
def row1_156_169 : List Nat := [prismNat% 73000000130156,prismNat% 73000000130157,prismNat% 73000000130158,prismNat% 73000000130159,prismNat% 73000000130160,prismNat% 73000000130161,prismNat% 73000000130162,prismNat% 73000000130163,prismNat% 73000000130164,prismNat% 73000000130165,prismNat% 73000000130166,prismNat% 73000000130167,prismNat% 73000000130168]
def row2_156_169 : List Nat := [prismNat% 73000000140156,prismNat% 73000000140157,prismNat% 73000000140158,prismNat% 73000000140159,prismNat% 73000000140160,prismNat% 73000000140161,prismNat% 73000000140162,prismNat% 73000000140163,prismNat% 73000000140164,prismNat% 73000000140165,prismNat% 73000000140166,prismNat% 73000000140167,prismNat% 73000000140168]
def row3_156_169 : List Nat := [prismNat% 73000000150156,prismNat% 73000000150157,prismNat% 73000000150158,prismNat% 73000000150159,prismNat% 73000000150160,prismNat% 73000000150161,prismNat% 73000000150162,prismNat% 73000000150163,prismNat% 73000000150164,prismNat% 73000000150165,prismNat% 73000000150166,prismNat% 73000000150167,prismNat% 73000000150168]
theorem fit0_156_169 : aligned core mask0 row0_156_169 row0_156_169 = true := by decide +kernel
#print axioms fit0_156_169
theorem fit1_156_169 : aligned core mask1 row0_156_169 row1_156_169 = true := by decide +kernel
#print axioms fit1_156_169
theorem fit2_156_169 : aligned core mask2 row0_156_169 row2_156_169 = true := by decide +kernel
#print axioms fit2_156_169
theorem fit3_156_169 : aligned core mask3 row0_156_169 row3_156_169 = true := by decide +kernel
#print axioms fit3_156_169
end
end Thomson.Prism.Route.Spin42.After73B
