import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_78_91 : List Nat := [prismNat% 64000000080078,prismNat% 64000000080079,prismNat% 64000000080080,prismNat% 64000000080081,prismNat% 64000000080082,prismNat% 64000000080083,prismNat% 64000000080084,prismNat% 64000000080085,prismNat% 64000000080086,prismNat% 64000000080087,prismNat% 64000000080088,prismNat% 64000000080089,prismNat% 64000000080090]
def row1_78_91 : List Nat := [prismNat% 64000000090078,prismNat% 64000000090079,prismNat% 64000000090080,prismNat% 64000000090081,prismNat% 64000000090082,prismNat% 64000000090083,prismNat% 64000000090084,prismNat% 64000000090085,prismNat% 64000000090086,prismNat% 64000000090087,prismNat% 64000000090088,prismNat% 64000000090089,prismNat% 64000000090090]
def row2_78_91 : List Nat := [prismNat% 64000000100078,prismNat% 64000000100079,prismNat% 64000000100080,prismNat% 64000000100081,prismNat% 64000000100082,prismNat% 64000000100083,prismNat% 64000000100084,prismNat% 64000000100085,prismNat% 64000000100086,prismNat% 64000000100087,prismNat% 64000000100088,prismNat% 64000000100089,prismNat% 64000000100090]
def row3_78_91 : List Nat := [prismNat% 64000000110078,prismNat% 64000000110079,prismNat% 64000000110080,prismNat% 64000000110081,prismNat% 64000000110082,prismNat% 64000000110083,prismNat% 64000000110084,prismNat% 64000000110085,prismNat% 64000000110086,prismNat% 64000000110087,prismNat% 64000000110088,prismNat% 64000000110089,prismNat% 64000000110090]
theorem fit0_78_91 : aligned core mask0 row0_78_91 row0_78_91 = true := by decide +kernel
#print axioms fit0_78_91
theorem fit1_78_91 : aligned core mask1 row0_78_91 row1_78_91 = true := by decide +kernel
#print axioms fit1_78_91
theorem fit2_78_91 : aligned core mask2 row0_78_91 row2_78_91 = true := by decide +kernel
#print axioms fit2_78_91
theorem fit3_78_91 : aligned core mask3 row0_78_91 row3_78_91 = true := by decide +kernel
#print axioms fit3_78_91
end
end Thomson.Prism.Route.Spin42.After64
