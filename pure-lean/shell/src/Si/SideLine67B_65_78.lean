import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_65_78 : List Nat := [prismNat% 67000000120065,prismNat% 67000000120066,prismNat% 67000000120067,prismNat% 67000000120068,prismNat% 67000000120069,prismNat% 67000000120070,prismNat% 67000000120071,prismNat% 67000000120072,prismNat% 67000000120073,prismNat% 67000000120074,prismNat% 67000000120075,prismNat% 67000000120076,prismNat% 67000000120077]
def row1_65_78 : List Nat := [prismNat% 67000000130065,prismNat% 67000000130066,prismNat% 67000000130067,prismNat% 67000000130068,prismNat% 67000000130069,prismNat% 67000000130070,prismNat% 67000000130071,prismNat% 67000000130072,prismNat% 67000000130073,prismNat% 67000000130074,prismNat% 67000000130075,prismNat% 67000000130076,prismNat% 67000000130077]
def row2_65_78 : List Nat := [prismNat% 67000000140065,prismNat% 67000000140066,prismNat% 67000000140067,prismNat% 67000000140068,prismNat% 67000000140069,prismNat% 67000000140070,prismNat% 67000000140071,prismNat% 67000000140072,prismNat% 67000000140073,prismNat% 67000000140074,prismNat% 67000000140075,prismNat% 67000000140076,prismNat% 67000000140077]
def row3_65_78 : List Nat := [prismNat% 67000000150065,prismNat% 67000000150066,prismNat% 67000000150067,prismNat% 67000000150068,prismNat% 67000000150069,prismNat% 67000000150070,prismNat% 67000000150071,prismNat% 67000000150072,prismNat% 67000000150073,prismNat% 67000000150074,prismNat% 67000000150075,prismNat% 67000000150076,prismNat% 67000000150077]
theorem fit0_65_78 : aligned core mask0 row0_65_78 row0_65_78 = true := by decide +kernel
#print axioms fit0_65_78
theorem fit1_65_78 : aligned core mask1 row0_65_78 row1_65_78 = true := by decide +kernel
#print axioms fit1_65_78
theorem fit2_65_78 : aligned core mask2 row0_65_78 row2_65_78 = true := by decide +kernel
#print axioms fit2_65_78
theorem fit3_65_78 : aligned core mask3 row0_65_78 row3_65_78 = true := by decide +kernel
#print axioms fit3_65_78
end
end Thomson.Prism.Route.Spin42.After67B
