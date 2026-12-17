import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_26_39 : List Nat := [prismNat% 73000000080026,prismNat% 73000000080027,prismNat% 73000000080028,prismNat% 73000000080029,prismNat% 73000000080030,prismNat% 73000000080031,prismNat% 73000000080032,prismNat% 73000000080033,prismNat% 73000000080034,prismNat% 73000000080035,prismNat% 73000000080036,prismNat% 73000000080037,prismNat% 73000000080038]
def row1_26_39 : List Nat := [prismNat% 73000000090026,prismNat% 73000000090027,prismNat% 73000000090028,prismNat% 73000000090029,prismNat% 73000000090030,prismNat% 73000000090031,prismNat% 73000000090032,prismNat% 73000000090033,prismNat% 73000000090034,prismNat% 73000000090035,prismNat% 73000000090036,prismNat% 73000000090037,prismNat% 73000000090038]
def row2_26_39 : List Nat := [prismNat% 73000000100026,prismNat% 73000000100027,prismNat% 73000000100028,prismNat% 73000000100029,prismNat% 73000000100030,prismNat% 73000000100031,prismNat% 73000000100032,prismNat% 73000000100033,prismNat% 73000000100034,prismNat% 73000000100035,prismNat% 73000000100036,prismNat% 73000000100037,prismNat% 73000000100038]
def row3_26_39 : List Nat := [prismNat% 73000000110026,prismNat% 73000000110027,prismNat% 73000000110028,prismNat% 73000000110029,prismNat% 73000000110030,prismNat% 73000000110031,prismNat% 73000000110032,prismNat% 73000000110033,prismNat% 73000000110034,prismNat% 73000000110035,prismNat% 73000000110036,prismNat% 73000000110037,prismNat% 73000000110038]
theorem fit0_26_39 : aligned core mask0 row0_26_39 row0_26_39 = true := by decide +kernel
#print axioms fit0_26_39
theorem fit1_26_39 : aligned core mask1 row0_26_39 row1_26_39 = true := by decide +kernel
#print axioms fit1_26_39
theorem fit2_26_39 : aligned core mask2 row0_26_39 row2_26_39 = true := by decide +kernel
#print axioms fit2_26_39
theorem fit3_26_39 : aligned core mask3 row0_26_39 row3_26_39 = true := by decide +kernel
#print axioms fit3_26_39
end
end Thomson.Prism.Route.Spin42.After73
