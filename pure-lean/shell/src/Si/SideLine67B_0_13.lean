import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_0_13 : List Nat := [prismNat% 67000000120000,prismNat% 67000000120001,prismNat% 67000000120002,prismNat% 67000000120003,prismNat% 67000000120004,prismNat% 67000000120005,prismNat% 67000000120006,prismNat% 67000000120007,prismNat% 67000000120008,prismNat% 67000000120009,prismNat% 67000000120010,prismNat% 67000000120011,prismNat% 67000000120012]
def row1_0_13 : List Nat := [prismNat% 67000000130000,prismNat% 67000000130001,prismNat% 67000000130002,prismNat% 67000000130003,prismNat% 67000000130004,prismNat% 67000000130005,prismNat% 67000000130006,prismNat% 67000000130007,prismNat% 67000000130008,prismNat% 67000000130009,prismNat% 67000000130010,prismNat% 67000000130011,prismNat% 67000000130012]
def row2_0_13 : List Nat := [prismNat% 67000000140000,prismNat% 67000000140001,prismNat% 67000000140002,prismNat% 67000000140003,prismNat% 67000000140004,prismNat% 67000000140005,prismNat% 67000000140006,prismNat% 67000000140007,prismNat% 67000000140008,prismNat% 67000000140009,prismNat% 67000000140010,prismNat% 67000000140011,prismNat% 67000000140012]
def row3_0_13 : List Nat := [prismNat% 67000000150000,prismNat% 67000000150001,prismNat% 67000000150002,prismNat% 67000000150003,prismNat% 67000000150004,prismNat% 67000000150005,prismNat% 67000000150006,prismNat% 67000000150007,prismNat% 67000000150008,prismNat% 67000000150009,prismNat% 67000000150010,prismNat% 67000000150011,prismNat% 67000000150012]
theorem fit0_0_13 : aligned core mask0 row0_0_13 row0_0_13 = true := by decide +kernel
#print axioms fit0_0_13
theorem fit1_0_13 : aligned core mask1 row0_0_13 row1_0_13 = true := by decide +kernel
#print axioms fit1_0_13
theorem fit2_0_13 : aligned core mask2 row0_0_13 row2_0_13 = true := by decide +kernel
#print axioms fit2_0_13
theorem fit3_0_13 : aligned core mask3 row0_0_13 row3_0_13 = true := by decide +kernel
#print axioms fit3_0_13
end
end Thomson.Prism.Route.Spin42.After67B
