import SideSpinMap42
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_13 : List Nat := [prismNat% 42000000080000,prismNat% 42000000080001,prismNat% 42000000080002,prismNat% 42000000080003,prismNat% 42000000080004,prismNat% 42000000080005,prismNat% 42000000080006,prismNat% 42000000080007,prismNat% 42000000080008,prismNat% 42000000080009,prismNat% 42000000080010,prismNat% 42000000080011,prismNat% 42000000080012]
def row1_0_13 : List Nat := [prismNat% 42000000090000,prismNat% 42000000090001,prismNat% 42000000090002,prismNat% 42000000090003,prismNat% 42000000090004,prismNat% 42000000090005,prismNat% 42000000090006,prismNat% 42000000090007,prismNat% 42000000090008,prismNat% 42000000090009,prismNat% 42000000090010,prismNat% 42000000090011,prismNat% 42000000090012]
def row2_0_13 : List Nat := [prismNat% 42000000100000,prismNat% 42000000100001,prismNat% 42000000100002,prismNat% 42000000100003,prismNat% 42000000100004,prismNat% 42000000100005,prismNat% 42000000100006,prismNat% 42000000100007,prismNat% 42000000100008,prismNat% 42000000100009,prismNat% 42000000100010,prismNat% 42000000100011,prismNat% 42000000100012]
def row3_0_13 : List Nat := [prismNat% 42000000110000,prismNat% 42000000110001,prismNat% 42000000110002,prismNat% 42000000110003,prismNat% 42000000110004,prismNat% 42000000110005,prismNat% 42000000110006,prismNat% 42000000110007,prismNat% 42000000110008,prismNat% 42000000110009,prismNat% 42000000110010,prismNat% 42000000110011,prismNat% 42000000110012]
theorem fit0_0_13 : aligned core mask0 row0_0_13 row0_0_13 = true := by decide +kernel
#print axioms fit0_0_13
theorem fit1_0_13 : aligned core mask1 row0_0_13 row1_0_13 = true := by decide +kernel
#print axioms fit1_0_13
theorem fit2_0_13 : aligned core mask2 row0_0_13 row2_0_13 = true := by decide +kernel
#print axioms fit2_0_13
theorem fit3_0_13 : aligned core mask3 row0_0_13 row3_0_13 = true := by decide +kernel
#print axioms fit3_0_13
end
end Thomson.Prism.Route.Spin42
