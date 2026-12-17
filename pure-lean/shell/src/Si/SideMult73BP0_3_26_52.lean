import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_26_52 : List Nat := [prismNat% 73000000150026,prismNat% 73000000150027,prismNat% 73000000150028,prismNat% 73000000150029,prismNat% 73000000150030,prismNat% 73000000150031,prismNat% 73000000150032,prismNat% 73000000150033,prismNat% 73000000150034,prismNat% 73000000150035,prismNat% 73000000150036,prismNat% 73000000150037,prismNat% 73000000150038,prismNat% 73000000150039,prismNat% 73000000150040,prismNat% 73000000150041,prismNat% 73000000150042,prismNat% 73000000150043,prismNat% 73000000150044,prismNat% 73000000150045,prismNat% 73000000150046,prismNat% 73000000150047,prismNat% 73000000150048,prismNat% 73000000150049,prismNat% 73000000150050,prismNat% 73000000150051]
def pay0_3_26_52 : Int := Stream.word (prismNat% 73003030026052)
theorem stamp0_3_26_52 : Run route0 (trace route0 (zeros core)) core list0_3_26_52 pay0_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_26_52
end
end Thomson.Prism.Route.Spin42.After73B
