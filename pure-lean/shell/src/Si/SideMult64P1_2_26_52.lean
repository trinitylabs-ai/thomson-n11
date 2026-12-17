import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_26_52 : List Nat := [prismNat% 64000000100026,prismNat% 64000000100027,prismNat% 64000000100028,prismNat% 64000000100029,prismNat% 64000000100030,prismNat% 64000000100031,prismNat% 64000000100032,prismNat% 64000000100033,prismNat% 64000000100034,prismNat% 64000000100035,prismNat% 64000000100036,prismNat% 64000000100037,prismNat% 64000000100038,prismNat% 64000000100039,prismNat% 64000000100040,prismNat% 64000000100041,prismNat% 64000000100042,prismNat% 64000000100043,prismNat% 64000000100044,prismNat% 64000000100045,prismNat% 64000000100046,prismNat% 64000000100047,prismNat% 64000000100048,prismNat% 64000000100049,prismNat% 64000000100050,prismNat% 64000000100051]
def pay1_2_26_52 : Int := Stream.word (prismNat% 64002021026052)
theorem stamp1_2_26_52 : Run route1 (trace route1 (zeros core)) core list1_2_26_52 pay1_2_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_26_52
end
end Thomson.Prism.Route.Spin42.After64
