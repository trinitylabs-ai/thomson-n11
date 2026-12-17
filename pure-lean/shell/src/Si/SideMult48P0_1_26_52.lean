import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_1_26_52 : List Nat := [prismNat% 48000000090026,prismNat% 48000000090027,prismNat% 48000000090028,prismNat% 48000000090029,prismNat% 48000000090030,prismNat% 48000000090031,prismNat% 48000000090032,prismNat% 48000000090033,prismNat% 48000000090034,prismNat% 48000000090035,prismNat% 48000000090036,prismNat% 48000000090037,prismNat% 48000000090038,prismNat% 48000000090039,prismNat% 48000000090040,prismNat% 48000000090041,prismNat% 48000000090042,prismNat% 48000000090043,prismNat% 48000000090044,prismNat% 48000000090045,prismNat% 48000000090046,prismNat% 48000000090047,prismNat% 48000000090048,prismNat% 48000000090049,prismNat% 48000000090050,prismNat% 48000000090051]
def pay0_1_26_52 : Int := Stream.word (prismNat% 48002010026052)
theorem stamp0_1_26_52 : Run route0 (trace route0 (zeros core)) core list0_1_26_52 pay0_1_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_1_26_52
end
end Thomson.Prism.Route.Spin42.Late
