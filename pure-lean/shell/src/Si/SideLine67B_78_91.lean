import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_78_91 : List Nat := [prismNat% 67000000120078,prismNat% 67000000120079,prismNat% 67000000120080,prismNat% 67000000120081,prismNat% 67000000120082,prismNat% 67000000120083,prismNat% 67000000120084,prismNat% 67000000120085,prismNat% 67000000120086,prismNat% 67000000120087,prismNat% 67000000120088,prismNat% 67000000120089,prismNat% 67000000120090]
def row1_78_91 : List Nat := [prismNat% 67000000130078,prismNat% 67000000130079,prismNat% 67000000130080,prismNat% 67000000130081,prismNat% 67000000130082,prismNat% 67000000130083,prismNat% 67000000130084,prismNat% 67000000130085,prismNat% 67000000130086,prismNat% 67000000130087,prismNat% 67000000130088,prismNat% 67000000130089,prismNat% 67000000130090]
def row2_78_91 : List Nat := [prismNat% 67000000140078,prismNat% 67000000140079,prismNat% 67000000140080,prismNat% 67000000140081,prismNat% 67000000140082,prismNat% 67000000140083,prismNat% 67000000140084,prismNat% 67000000140085,prismNat% 67000000140086,prismNat% 67000000140087,prismNat% 67000000140088,prismNat% 67000000140089,prismNat% 67000000140090]
def row3_78_91 : List Nat := [prismNat% 67000000150078,prismNat% 67000000150079,prismNat% 67000000150080,prismNat% 67000000150081,prismNat% 67000000150082,prismNat% 67000000150083,prismNat% 67000000150084,prismNat% 67000000150085,prismNat% 67000000150086,prismNat% 67000000150087,prismNat% 67000000150088,prismNat% 67000000150089,prismNat% 67000000150090]
theorem fit0_78_91 : aligned core mask0 row0_78_91 row0_78_91 = true := by decide +kernel
#print axioms fit0_78_91
theorem fit1_78_91 : aligned core mask1 row0_78_91 row1_78_91 = true := by decide +kernel
#print axioms fit1_78_91
theorem fit2_78_91 : aligned core mask2 row0_78_91 row2_78_91 = true := by decide +kernel
#print axioms fit2_78_91
theorem fit3_78_91 : aligned core mask3 row0_78_91 row3_78_91 = true := by decide +kernel
#print axioms fit3_78_91
end
end Thomson.Prism.Route.Spin42.After67B
