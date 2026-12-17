import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_2_26_52 : List Nat := [prismNat% 60000000100026,prismNat% 60000000100027,prismNat% 60000000100028,prismNat% 60000000100029,prismNat% 60000000100030,prismNat% 60000000100031,prismNat% 60000000100032,prismNat% 60000000100033,prismNat% 60000000100034,prismNat% 60000000100035,prismNat% 60000000100036,prismNat% 60000000100037,prismNat% 60000000100038,prismNat% 60000000100039,prismNat% 60000000100040,prismNat% 60000000100041,prismNat% 60000000100042,prismNat% 60000000100043,prismNat% 60000000100044,prismNat% 60000000100045,prismNat% 60000000100046,prismNat% 60000000100047,prismNat% 60000000100048,prismNat% 60000000100049,prismNat% 60000000100050,prismNat% 60000000100051]
def pay1_2_26_52 : Int := Stream.word (prismNat% 60002021026052)
theorem stamp1_2_26_52 : Run route1 (trace route1 (zeros core)) core list1_2_26_52 pay1_2_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_2_26_52
end
end Thomson.Prism.Route.Spin42.After60
