import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.Late
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_78_104 : List Nat := [prismNat% 48000000090078,prismNat% 48000000090079,prismNat% 48000000090080,prismNat% 48000000090081,prismNat% 48000000090082,prismNat% 48000000090083,prismNat% 48000000090084,prismNat% 48000000090085,prismNat% 48000000090086,prismNat% 48000000090087,prismNat% 48000000090088,prismNat% 48000000090089,prismNat% 48000000090090,prismNat% 48000000090091,prismNat% 48000000090092,prismNat% 48000000090093,prismNat% 48000000090094,prismNat% 48000000090095,prismNat% 48000000090096,prismNat% 48000000090097,prismNat% 48000000090098,prismNat% 48000000090099,prismNat% 48000000090100,prismNat% 48000000090101,prismNat% 48000000090102,prismNat% 48000000090103]
def pay2_1_78_104 : Int := Stream.word (prismNat% 48002012078104)
theorem stamp2_1_78_104 : Run route2 (trace route2 (zeros core)) core list2_1_78_104 pay2_1_78_104 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_78_104
end
end Thomson.Prism.Route.Spin42.Late
