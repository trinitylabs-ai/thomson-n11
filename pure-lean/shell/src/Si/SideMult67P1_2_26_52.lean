import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_26_52 : List Nat := [prismNat% 67000000100026,prismNat% 67000000100027,prismNat% 67000000100028,prismNat% 67000000100029,prismNat% 67000000100030,prismNat% 67000000100031,prismNat% 67000000100032,prismNat% 67000000100033,prismNat% 67000000100034,prismNat% 67000000100035,prismNat% 67000000100036,prismNat% 67000000100037,prismNat% 67000000100038,prismNat% 67000000100039,prismNat% 67000000100040,prismNat% 67000000100041,prismNat% 67000000100042,prismNat% 67000000100043,prismNat% 67000000100044,prismNat% 67000000100045,prismNat% 67000000100046,prismNat% 67000000100047,prismNat% 67000000100048,prismNat% 67000000100049,prismNat% 67000000100050,prismNat% 67000000100051]
def pay1_2_26_52 : Int := Stream.word (prismNat% 67002021026052)
theorem stamp1_2_26_52 : Run route1 (trace route1 (zeros core)) core list1_2_26_52 pay1_2_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_26_52
end
end Thomson.Prism.Route.Spin42.After67
