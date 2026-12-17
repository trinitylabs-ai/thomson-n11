import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_182_195 : List Nat := [prismNat% 67000000080182,prismNat% 67000000080183,prismNat% 67000000080184,prismNat% 67000000080185,prismNat% 67000000080186,prismNat% 67000000080187,prismNat% 67000000080188,prismNat% 67000000080189,prismNat% 67000000080190,prismNat% 67000000080191,prismNat% 67000000080192,prismNat% 67000000080193,prismNat% 67000000080194]
def row1_182_195 : List Nat := [prismNat% 67000000090182,prismNat% 67000000090183,prismNat% 67000000090184,prismNat% 67000000090185,prismNat% 67000000090186,prismNat% 67000000090187,prismNat% 67000000090188,prismNat% 67000000090189,prismNat% 67000000090190,prismNat% 67000000090191,prismNat% 67000000090192,prismNat% 67000000090193,prismNat% 67000000090194]
def row2_182_195 : List Nat := [prismNat% 67000000100182,prismNat% 67000000100183,prismNat% 67000000100184,prismNat% 67000000100185,prismNat% 67000000100186,prismNat% 67000000100187,prismNat% 67000000100188,prismNat% 67000000100189,prismNat% 67000000100190,prismNat% 67000000100191,prismNat% 67000000100192,prismNat% 67000000100193,prismNat% 67000000100194]
def row3_182_195 : List Nat := [prismNat% 67000000110182,prismNat% 67000000110183,prismNat% 67000000110184,prismNat% 67000000110185,prismNat% 67000000110186,prismNat% 67000000110187,prismNat% 67000000110188,prismNat% 67000000110189,prismNat% 67000000110190,prismNat% 67000000110191,prismNat% 67000000110192,prismNat% 67000000110193,prismNat% 67000000110194]
theorem fit0_182_195 : aligned core mask0 row0_182_195 row0_182_195 = true := by decide +kernel
#print axioms fit0_182_195
theorem fit1_182_195 : aligned core mask1 row0_182_195 row1_182_195 = true := by decide +kernel
#print axioms fit1_182_195
theorem fit2_182_195 : aligned core mask2 row0_182_195 row2_182_195 = true := by decide +kernel
#print axioms fit2_182_195
theorem fit3_182_195 : aligned core mask3 row0_182_195 row3_182_195 = true := by decide +kernel
#print axioms fit3_182_195
end
end Thomson.Prism.Route.Spin42.After67
