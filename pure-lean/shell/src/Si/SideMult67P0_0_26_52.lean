import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_0_26_52 : List Nat := [prismNat% 67000000080026,prismNat% 67000000080027,prismNat% 67000000080028,prismNat% 67000000080029,prismNat% 67000000080030,prismNat% 67000000080031,prismNat% 67000000080032,prismNat% 67000000080033,prismNat% 67000000080034,prismNat% 67000000080035,prismNat% 67000000080036,prismNat% 67000000080037,prismNat% 67000000080038,prismNat% 67000000080039,prismNat% 67000000080040,prismNat% 67000000080041,prismNat% 67000000080042,prismNat% 67000000080043,prismNat% 67000000080044,prismNat% 67000000080045,prismNat% 67000000080046,prismNat% 67000000080047,prismNat% 67000000080048,prismNat% 67000000080049,prismNat% 67000000080050,prismNat% 67000000080051]
def pay0_0_26_52 : Int := Stream.word (prismNat% 67002000026052)
theorem stamp0_0_26_52 : Run route0 (trace route0 (zeros core)) core list0_0_26_52 pay0_0_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_0_26_52
end
end Thomson.Prism.Route.Spin42.After67
