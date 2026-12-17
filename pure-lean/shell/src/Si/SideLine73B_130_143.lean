import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_130_143 : List Nat := [prismNat% 73000000120130,prismNat% 73000000120131,prismNat% 73000000120132,prismNat% 73000000120133,prismNat% 73000000120134,prismNat% 73000000120135,prismNat% 73000000120136,prismNat% 73000000120137,prismNat% 73000000120138,prismNat% 73000000120139,prismNat% 73000000120140,prismNat% 73000000120141,prismNat% 73000000120142]
def row1_130_143 : List Nat := [prismNat% 73000000130130,prismNat% 73000000130131,prismNat% 73000000130132,prismNat% 73000000130133,prismNat% 73000000130134,prismNat% 73000000130135,prismNat% 73000000130136,prismNat% 73000000130137,prismNat% 73000000130138,prismNat% 73000000130139,prismNat% 73000000130140,prismNat% 73000000130141,prismNat% 73000000130142]
def row2_130_143 : List Nat := [prismNat% 73000000140130,prismNat% 73000000140131,prismNat% 73000000140132,prismNat% 73000000140133,prismNat% 73000000140134,prismNat% 73000000140135,prismNat% 73000000140136,prismNat% 73000000140137,prismNat% 73000000140138,prismNat% 73000000140139,prismNat% 73000000140140,prismNat% 73000000140141,prismNat% 73000000140142]
def row3_130_143 : List Nat := [prismNat% 73000000150130,prismNat% 73000000150131,prismNat% 73000000150132,prismNat% 73000000150133,prismNat% 73000000150134,prismNat% 73000000150135,prismNat% 73000000150136,prismNat% 73000000150137,prismNat% 73000000150138,prismNat% 73000000150139,prismNat% 73000000150140,prismNat% 73000000150141,prismNat% 73000000150142]
theorem fit0_130_143 : aligned core mask0 row0_130_143 row0_130_143 = true := by decide +kernel
#print axioms fit0_130_143
theorem fit1_130_143 : aligned core mask1 row0_130_143 row1_130_143 = true := by decide +kernel
#print axioms fit1_130_143
theorem fit2_130_143 : aligned core mask2 row0_130_143 row2_130_143 = true := by decide +kernel
#print axioms fit2_130_143
theorem fit3_130_143 : aligned core mask3 row0_130_143 row3_130_143 = true := by decide +kernel
#print axioms fit3_130_143
end
end Thomson.Prism.Route.Spin42.After73B
