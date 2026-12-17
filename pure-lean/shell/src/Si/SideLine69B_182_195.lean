import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_182_195 : List Nat := [prismNat% 69000000120182,prismNat% 69000000120183,prismNat% 69000000120184,prismNat% 69000000120185,prismNat% 69000000120186,prismNat% 69000000120187,prismNat% 69000000120188,prismNat% 69000000120189,prismNat% 69000000120190,prismNat% 69000000120191,prismNat% 69000000120192,prismNat% 69000000120193,prismNat% 69000000120194]
def row1_182_195 : List Nat := [prismNat% 69000000130182,prismNat% 69000000130183,prismNat% 69000000130184,prismNat% 69000000130185,prismNat% 69000000130186,prismNat% 69000000130187,prismNat% 69000000130188,prismNat% 69000000130189,prismNat% 69000000130190,prismNat% 69000000130191,prismNat% 69000000130192,prismNat% 69000000130193,prismNat% 69000000130194]
def row2_182_195 : List Nat := [prismNat% 69000000140182,prismNat% 69000000140183,prismNat% 69000000140184,prismNat% 69000000140185,prismNat% 69000000140186,prismNat% 69000000140187,prismNat% 69000000140188,prismNat% 69000000140189,prismNat% 69000000140190,prismNat% 69000000140191,prismNat% 69000000140192,prismNat% 69000000140193,prismNat% 69000000140194]
def row3_182_195 : List Nat := [prismNat% 69000000150182,prismNat% 69000000150183,prismNat% 69000000150184,prismNat% 69000000150185,prismNat% 69000000150186,prismNat% 69000000150187,prismNat% 69000000150188,prismNat% 69000000150189,prismNat% 69000000150190,prismNat% 69000000150191,prismNat% 69000000150192,prismNat% 69000000150193,prismNat% 69000000150194]
theorem fit0_182_195 : aligned core mask0 row0_182_195 row0_182_195 = true := by decide +kernel
#print axioms fit0_182_195
theorem fit1_182_195 : aligned core mask1 row0_182_195 row1_182_195 = true := by decide +kernel
#print axioms fit1_182_195
theorem fit2_182_195 : aligned core mask2 row0_182_195 row2_182_195 = true := by decide +kernel
#print axioms fit2_182_195
theorem fit3_182_195 : aligned core mask3 row0_182_195 row3_182_195 = true := by decide +kernel
#print axioms fit3_182_195
end
end Thomson.Prism.Route.Spin42.After69B
