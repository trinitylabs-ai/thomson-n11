import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_13_26 : List Nat := [prismNat% 60000000080013,prismNat% 60000000080014,prismNat% 60000000080015,prismNat% 60000000080016,prismNat% 60000000080017,prismNat% 60000000080018,prismNat% 60000000080019,prismNat% 60000000080020,prismNat% 60000000080021,prismNat% 60000000080022,prismNat% 60000000080023,prismNat% 60000000080024,prismNat% 60000000080025]
def row1_13_26 : List Nat := [prismNat% 60000000090013,prismNat% 60000000090014,prismNat% 60000000090015,prismNat% 60000000090016,prismNat% 60000000090017,prismNat% 60000000090018,prismNat% 60000000090019,prismNat% 60000000090020,prismNat% 60000000090021,prismNat% 60000000090022,prismNat% 60000000090023,prismNat% 60000000090024,prismNat% 60000000090025]
def row2_13_26 : List Nat := [prismNat% 60000000100013,prismNat% 60000000100014,prismNat% 60000000100015,prismNat% 60000000100016,prismNat% 60000000100017,prismNat% 60000000100018,prismNat% 60000000100019,prismNat% 60000000100020,prismNat% 60000000100021,prismNat% 60000000100022,prismNat% 60000000100023,prismNat% 60000000100024,prismNat% 60000000100025]
def row3_13_26 : List Nat := [prismNat% 60000000110013,prismNat% 60000000110014,prismNat% 60000000110015,prismNat% 60000000110016,prismNat% 60000000110017,prismNat% 60000000110018,prismNat% 60000000110019,prismNat% 60000000110020,prismNat% 60000000110021,prismNat% 60000000110022,prismNat% 60000000110023,prismNat% 60000000110024,prismNat% 60000000110025]
theorem fit0_13_26 : aligned core mask0 row0_13_26 row0_13_26 = true := by decide +kernel
#print axioms fit0_13_26
theorem fit1_13_26 : aligned core mask1 row0_13_26 row1_13_26 = true := by decide +kernel
#print axioms fit1_13_26
theorem fit2_13_26 : aligned core mask2 row0_13_26 row2_13_26 = true := by decide +kernel
#print axioms fit2_13_26
theorem fit3_13_26 : aligned core mask3 row0_13_26 row3_13_26 = true := by decide +kernel
#print axioms fit3_13_26
end
end Thomson.Prism.Route.Spin42.After60
