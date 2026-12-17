import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_130_143 : List Nat := [prismNat% 69000000120130,prismNat% 69000000120131,prismNat% 69000000120132,prismNat% 69000000120133,prismNat% 69000000120134,prismNat% 69000000120135,prismNat% 69000000120136,prismNat% 69000000120137,prismNat% 69000000120138,prismNat% 69000000120139,prismNat% 69000000120140,prismNat% 69000000120141,prismNat% 69000000120142]
def row1_130_143 : List Nat := [prismNat% 69000000130130,prismNat% 69000000130131,prismNat% 69000000130132,prismNat% 69000000130133,prismNat% 69000000130134,prismNat% 69000000130135,prismNat% 69000000130136,prismNat% 69000000130137,prismNat% 69000000130138,prismNat% 69000000130139,prismNat% 69000000130140,prismNat% 69000000130141,prismNat% 69000000130142]
def row2_130_143 : List Nat := [prismNat% 69000000140130,prismNat% 69000000140131,prismNat% 69000000140132,prismNat% 69000000140133,prismNat% 69000000140134,prismNat% 69000000140135,prismNat% 69000000140136,prismNat% 69000000140137,prismNat% 69000000140138,prismNat% 69000000140139,prismNat% 69000000140140,prismNat% 69000000140141,prismNat% 69000000140142]
def row3_130_143 : List Nat := [prismNat% 69000000150130,prismNat% 69000000150131,prismNat% 69000000150132,prismNat% 69000000150133,prismNat% 69000000150134,prismNat% 69000000150135,prismNat% 69000000150136,prismNat% 69000000150137,prismNat% 69000000150138,prismNat% 69000000150139,prismNat% 69000000150140,prismNat% 69000000150141,prismNat% 69000000150142]
theorem fit0_130_143 : aligned core mask0 row0_130_143 row0_130_143 = true := by decide +kernel
#print axioms fit0_130_143
theorem fit1_130_143 : aligned core mask1 row0_130_143 row1_130_143 = true := by decide +kernel
#print axioms fit1_130_143
theorem fit2_130_143 : aligned core mask2 row0_130_143 row2_130_143 = true := by decide +kernel
#print axioms fit2_130_143
theorem fit3_130_143 : aligned core mask3 row0_130_143 row3_130_143 = true := by decide +kernel
#print axioms fit3_130_143
end
end Thomson.Prism.Route.Spin42.After69B
