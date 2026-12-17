import SideSpinMap42
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def row0_13_26 : List Nat := [prismNat% 73000000120013,prismNat% 73000000120014,prismNat% 73000000120015,prismNat% 73000000120016,prismNat% 73000000120017,prismNat% 73000000120018,prismNat% 73000000120019,prismNat% 73000000120020,prismNat% 73000000120021,prismNat% 73000000120022,prismNat% 73000000120023,prismNat% 73000000120024,prismNat% 73000000120025]
def row1_13_26 : List Nat := [prismNat% 73000000130013,prismNat% 73000000130014,prismNat% 73000000130015,prismNat% 73000000130016,prismNat% 73000000130017,prismNat% 73000000130018,prismNat% 73000000130019,prismNat% 73000000130020,prismNat% 73000000130021,prismNat% 73000000130022,prismNat% 73000000130023,prismNat% 73000000130024,prismNat% 73000000130025]
def row2_13_26 : List Nat := [prismNat% 73000000140013,prismNat% 73000000140014,prismNat% 73000000140015,prismNat% 73000000140016,prismNat% 73000000140017,prismNat% 73000000140018,prismNat% 73000000140019,prismNat% 73000000140020,prismNat% 73000000140021,prismNat% 73000000140022,prismNat% 73000000140023,prismNat% 73000000140024,prismNat% 73000000140025]
def row3_13_26 : List Nat := [prismNat% 73000000150013,prismNat% 73000000150014,prismNat% 73000000150015,prismNat% 73000000150016,prismNat% 73000000150017,prismNat% 73000000150018,prismNat% 73000000150019,prismNat% 73000000150020,prismNat% 73000000150021,prismNat% 73000000150022,prismNat% 73000000150023,prismNat% 73000000150024,prismNat% 73000000150025]
theorem fit0_13_26 : aligned core mask0 row0_13_26 row0_13_26 = true := by decide +kernel
#print axioms fit0_13_26
theorem fit1_13_26 : aligned core mask1 row0_13_26 row1_13_26 = true := by decide +kernel
#print axioms fit1_13_26
theorem fit2_13_26 : aligned core mask2 row0_13_26 row2_13_26 = true := by decide +kernel
#print axioms fit2_13_26
theorem fit3_13_26 : aligned core mask3 row0_13_26 row3_13_26 = true := by decide +kernel
#print axioms fit3_13_26
end
end Thomson.Prism.Route.Spin42.After73B
