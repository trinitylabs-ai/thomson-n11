import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_91_104 : List Nat := [prismNat% 69000000080091,prismNat% 69000000080092,prismNat% 69000000080093,prismNat% 69000000080094,prismNat% 69000000080095,prismNat% 69000000080096,prismNat% 69000000080097,prismNat% 69000000080098,prismNat% 69000000080099,prismNat% 69000000080100,prismNat% 69000000080101,prismNat% 69000000080102,prismNat% 69000000080103]
def row1_91_104 : List Nat := [prismNat% 69000000090091,prismNat% 69000000090092,prismNat% 69000000090093,prismNat% 69000000090094,prismNat% 69000000090095,prismNat% 69000000090096,prismNat% 69000000090097,prismNat% 69000000090098,prismNat% 69000000090099,prismNat% 69000000090100,prismNat% 69000000090101,prismNat% 69000000090102,prismNat% 69000000090103]
def row2_91_104 : List Nat := [prismNat% 69000000100091,prismNat% 69000000100092,prismNat% 69000000100093,prismNat% 69000000100094,prismNat% 69000000100095,prismNat% 69000000100096,prismNat% 69000000100097,prismNat% 69000000100098,prismNat% 69000000100099,prismNat% 69000000100100,prismNat% 69000000100101,prismNat% 69000000100102,prismNat% 69000000100103]
def row3_91_104 : List Nat := [prismNat% 69000000110091,prismNat% 69000000110092,prismNat% 69000000110093,prismNat% 69000000110094,prismNat% 69000000110095,prismNat% 69000000110096,prismNat% 69000000110097,prismNat% 69000000110098,prismNat% 69000000110099,prismNat% 69000000110100,prismNat% 69000000110101,prismNat% 69000000110102,prismNat% 69000000110103]
theorem fit0_91_104 : aligned core mask0 row0_91_104 row0_91_104 = true := by decide +kernel
#print axioms fit0_91_104
theorem fit1_91_104 : aligned core mask1 row0_91_104 row1_91_104 = true := by decide +kernel
#print axioms fit1_91_104
theorem fit2_91_104 : aligned core mask2 row0_91_104 row2_91_104 = true := by decide +kernel
#print axioms fit2_91_104
theorem fit3_91_104 : aligned core mask3 row0_91_104 row3_91_104 = true := by decide +kernel
#print axioms fit3_91_104
end
end Thomson.Prism.Route.Spin42.After69
