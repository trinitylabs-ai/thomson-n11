import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_195_209 : List Nat := [prismNat% 73000000120195,prismNat% 73000000120196,prismNat% 73000000120197,prismNat% 73000000120198,prismNat% 73000000120199,prismNat% 73000000120200,prismNat% 73000000120201,prismNat% 73000000120202,prismNat% 73000000120203,prismNat% 73000000120204,prismNat% 73000000120205,prismNat% 73000000120206,prismNat% 73000000120207,prismNat% 73000000120208]
def row1_195_209 : List Nat := [prismNat% 73000000130195,prismNat% 73000000130196,prismNat% 73000000130197,prismNat% 73000000130198,prismNat% 73000000130199,prismNat% 73000000130200,prismNat% 73000000130201,prismNat% 73000000130202,prismNat% 73000000130203,prismNat% 73000000130204,prismNat% 73000000130205,prismNat% 73000000130206,prismNat% 73000000130207,prismNat% 73000000130208]
def row2_195_209 : List Nat := [prismNat% 73000000140195,prismNat% 73000000140196,prismNat% 73000000140197,prismNat% 73000000140198,prismNat% 73000000140199,prismNat% 73000000140200,prismNat% 73000000140201,prismNat% 73000000140202,prismNat% 73000000140203,prismNat% 73000000140204,prismNat% 73000000140205,prismNat% 73000000140206,prismNat% 73000000140207,prismNat% 73000000140208]
def row3_195_209 : List Nat := [prismNat% 73000000150195,prismNat% 73000000150196,prismNat% 73000000150197,prismNat% 73000000150198,prismNat% 73000000150199,prismNat% 73000000150200,prismNat% 73000000150201,prismNat% 73000000150202,prismNat% 73000000150203,prismNat% 73000000150204,prismNat% 73000000150205,prismNat% 73000000150206,prismNat% 73000000150207,prismNat% 73000000150208]
theorem fit0_195_209 : aligned core mask0 row0_195_209 row0_195_209 = true := by decide +kernel
#print axioms fit0_195_209
theorem fit1_195_209 : aligned core mask1 row0_195_209 row1_195_209 = true := by decide +kernel
#print axioms fit1_195_209
theorem fit2_195_209 : aligned core mask2 row0_195_209 row2_195_209 = true := by decide +kernel
#print axioms fit2_195_209
theorem fit3_195_209 : aligned core mask3 row0_195_209 row3_195_209 = true := by decide +kernel
#print axioms fit3_195_209
end
end Thomson.Prism.Route.Spin42.After73B
