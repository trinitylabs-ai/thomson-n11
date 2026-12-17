import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_0_26_52 : List Nat := [prismNat% 67000000120026,prismNat% 67000000120027,prismNat% 67000000120028,prismNat% 67000000120029,prismNat% 67000000120030,prismNat% 67000000120031,prismNat% 67000000120032,prismNat% 67000000120033,prismNat% 67000000120034,prismNat% 67000000120035,prismNat% 67000000120036,prismNat% 67000000120037,prismNat% 67000000120038,prismNat% 67000000120039,prismNat% 67000000120040,prismNat% 67000000120041,prismNat% 67000000120042,prismNat% 67000000120043,prismNat% 67000000120044,prismNat% 67000000120045,prismNat% 67000000120046,prismNat% 67000000120047,prismNat% 67000000120048,prismNat% 67000000120049,prismNat% 67000000120050,prismNat% 67000000120051]
def pay2_0_26_52 : Int := Stream.word (prismNat% 67003002026052)
theorem stamp2_0_26_52 : Run route2 (trace route2 (zeros core)) core list2_0_26_52 pay2_0_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_0_26_52
end
end Thomson.Prism.Route.Spin42.After67B
