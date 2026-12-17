import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After69B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_91_104 : List Nat := [prismNat% 69000000120091,prismNat% 69000000120092,prismNat% 69000000120093,prismNat% 69000000120094,prismNat% 69000000120095,prismNat% 69000000120096,prismNat% 69000000120097,prismNat% 69000000120098,prismNat% 69000000120099,prismNat% 69000000120100,prismNat% 69000000120101,prismNat% 69000000120102,prismNat% 69000000120103]
def row1_91_104 : List Nat := [prismNat% 69000000130091,prismNat% 69000000130092,prismNat% 69000000130093,prismNat% 69000000130094,prismNat% 69000000130095,prismNat% 69000000130096,prismNat% 69000000130097,prismNat% 69000000130098,prismNat% 69000000130099,prismNat% 69000000130100,prismNat% 69000000130101,prismNat% 69000000130102,prismNat% 69000000130103]
def row2_91_104 : List Nat := [prismNat% 69000000140091,prismNat% 69000000140092,prismNat% 69000000140093,prismNat% 69000000140094,prismNat% 69000000140095,prismNat% 69000000140096,prismNat% 69000000140097,prismNat% 69000000140098,prismNat% 69000000140099,prismNat% 69000000140100,prismNat% 69000000140101,prismNat% 69000000140102,prismNat% 69000000140103]
def row3_91_104 : List Nat := [prismNat% 69000000150091,prismNat% 69000000150092,prismNat% 69000000150093,prismNat% 69000000150094,prismNat% 69000000150095,prismNat% 69000000150096,prismNat% 69000000150097,prismNat% 69000000150098,prismNat% 69000000150099,prismNat% 69000000150100,prismNat% 69000000150101,prismNat% 69000000150102,prismNat% 69000000150103]
theorem fit0_91_104 : aligned core mask0 row0_91_104 row0_91_104 = true := by decide +kernel
#print axioms fit0_91_104
theorem fit1_91_104 : aligned core mask1 row0_91_104 row1_91_104 = true := by decide +kernel
#print axioms fit1_91_104
theorem fit2_91_104 : aligned core mask2 row0_91_104 row2_91_104 = true := by decide +kernel
#print axioms fit2_91_104
theorem fit3_91_104 : aligned core mask3 row0_91_104 row3_91_104 = true := by decide +kernel
#print axioms fit3_91_104
end
end Thomson.Prism.Route.Spin42.After69B
