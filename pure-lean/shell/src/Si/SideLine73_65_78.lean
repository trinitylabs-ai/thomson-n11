import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_65_78 : List Nat := [prismNat% 73000000080065,prismNat% 73000000080066,prismNat% 73000000080067,prismNat% 73000000080068,prismNat% 73000000080069,prismNat% 73000000080070,prismNat% 73000000080071,prismNat% 73000000080072,prismNat% 73000000080073,prismNat% 73000000080074,prismNat% 73000000080075,prismNat% 73000000080076,prismNat% 73000000080077]
def row1_65_78 : List Nat := [prismNat% 73000000090065,prismNat% 73000000090066,prismNat% 73000000090067,prismNat% 73000000090068,prismNat% 73000000090069,prismNat% 73000000090070,prismNat% 73000000090071,prismNat% 73000000090072,prismNat% 73000000090073,prismNat% 73000000090074,prismNat% 73000000090075,prismNat% 73000000090076,prismNat% 73000000090077]
def row2_65_78 : List Nat := [prismNat% 73000000100065,prismNat% 73000000100066,prismNat% 73000000100067,prismNat% 73000000100068,prismNat% 73000000100069,prismNat% 73000000100070,prismNat% 73000000100071,prismNat% 73000000100072,prismNat% 73000000100073,prismNat% 73000000100074,prismNat% 73000000100075,prismNat% 73000000100076,prismNat% 73000000100077]
def row3_65_78 : List Nat := [prismNat% 73000000110065,prismNat% 73000000110066,prismNat% 73000000110067,prismNat% 73000000110068,prismNat% 73000000110069,prismNat% 73000000110070,prismNat% 73000000110071,prismNat% 73000000110072,prismNat% 73000000110073,prismNat% 73000000110074,prismNat% 73000000110075,prismNat% 73000000110076,prismNat% 73000000110077]
theorem fit0_65_78 : aligned core mask0 row0_65_78 row0_65_78 = true := by decide +kernel
#print axioms fit0_65_78
theorem fit1_65_78 : aligned core mask1 row0_65_78 row1_65_78 = true := by decide +kernel
#print axioms fit1_65_78
theorem fit2_65_78 : aligned core mask2 row0_65_78 row2_65_78 = true := by decide +kernel
#print axioms fit2_65_78
theorem fit3_65_78 : aligned core mask3 row0_65_78 row3_65_78 = true := by decide +kernel
#print axioms fit3_65_78
end
end Thomson.Prism.Route.Spin42.After73
