import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_13 : List Nat := [prismNat% 48000000080000,prismNat% 48000000080001,prismNat% 48000000080002,prismNat% 48000000080003,prismNat% 48000000080004,prismNat% 48000000080005,prismNat% 48000000080006,prismNat% 48000000080007,prismNat% 48000000080008,prismNat% 48000000080009,prismNat% 48000000080010,prismNat% 48000000080011,prismNat% 48000000080012]
def row1_0_13 : List Nat := [prismNat% 48000000090000,prismNat% 48000000090001,prismNat% 48000000090002,prismNat% 48000000090003,prismNat% 48000000090004,prismNat% 48000000090005,prismNat% 48000000090006,prismNat% 48000000090007,prismNat% 48000000090008,prismNat% 48000000090009,prismNat% 48000000090010,prismNat% 48000000090011,prismNat% 48000000090012]
def row2_0_13 : List Nat := [prismNat% 48000000100000,prismNat% 48000000100001,prismNat% 48000000100002,prismNat% 48000000100003,prismNat% 48000000100004,prismNat% 48000000100005,prismNat% 48000000100006,prismNat% 48000000100007,prismNat% 48000000100008,prismNat% 48000000100009,prismNat% 48000000100010,prismNat% 48000000100011,prismNat% 48000000100012]
def row3_0_13 : List Nat := [prismNat% 48000000110000,prismNat% 48000000110001,prismNat% 48000000110002,prismNat% 48000000110003,prismNat% 48000000110004,prismNat% 48000000110005,prismNat% 48000000110006,prismNat% 48000000110007,prismNat% 48000000110008,prismNat% 48000000110009,prismNat% 48000000110010,prismNat% 48000000110011,prismNat% 48000000110012]
theorem fit0_0_13 : aligned core mask0 row0_0_13 row0_0_13 = true := by decide +kernel
#print axioms fit0_0_13
theorem fit1_0_13 : aligned core mask1 row0_0_13 row1_0_13 = true := by decide +kernel
#print axioms fit1_0_13
theorem fit2_0_13 : aligned core mask2 row0_0_13 row2_0_13 = true := by decide +kernel
#print axioms fit2_0_13
theorem fit3_0_13 : aligned core mask3 row0_0_13 row3_0_13 = true := by decide +kernel
#print axioms fit3_0_13
end
end Thomson.Prism.Route.Spin42.Late
