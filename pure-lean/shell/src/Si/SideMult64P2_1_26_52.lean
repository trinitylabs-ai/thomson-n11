import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_26_52 : List Nat := [prismNat% 64000000090026,prismNat% 64000000090027,prismNat% 64000000090028,prismNat% 64000000090029,prismNat% 64000000090030,prismNat% 64000000090031,prismNat% 64000000090032,prismNat% 64000000090033,prismNat% 64000000090034,prismNat% 64000000090035,prismNat% 64000000090036,prismNat% 64000000090037,prismNat% 64000000090038,prismNat% 64000000090039,prismNat% 64000000090040,prismNat% 64000000090041,prismNat% 64000000090042,prismNat% 64000000090043,prismNat% 64000000090044,prismNat% 64000000090045,prismNat% 64000000090046,prismNat% 64000000090047,prismNat% 64000000090048,prismNat% 64000000090049,prismNat% 64000000090050,prismNat% 64000000090051]
def pay2_1_26_52 : Int := Stream.word (prismNat% 64002012026052)
theorem stamp2_1_26_52 : Run route2 (trace route2 (zeros core)) core list2_1_26_52 pay2_1_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_26_52
end
end Thomson.Prism.Route.Spin42.After64
