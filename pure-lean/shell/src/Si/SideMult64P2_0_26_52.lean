import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_26_52 : List Nat := [prismNat% 64000000080026,prismNat% 64000000080027,prismNat% 64000000080028,prismNat% 64000000080029,prismNat% 64000000080030,prismNat% 64000000080031,prismNat% 64000000080032,prismNat% 64000000080033,prismNat% 64000000080034,prismNat% 64000000080035,prismNat% 64000000080036,prismNat% 64000000080037,prismNat% 64000000080038,prismNat% 64000000080039,prismNat% 64000000080040,prismNat% 64000000080041,prismNat% 64000000080042,prismNat% 64000000080043,prismNat% 64000000080044,prismNat% 64000000080045,prismNat% 64000000080046,prismNat% 64000000080047,prismNat% 64000000080048,prismNat% 64000000080049,prismNat% 64000000080050,prismNat% 64000000080051]
def pay2_0_26_52 : Int := Stream.word (prismNat% 64002002026052)
theorem stamp2_0_26_52 : Run route2 (trace route2 (zeros core)) core list2_0_26_52 pay2_0_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_26_52
end
end Thomson.Prism.Route.Spin42.After64
