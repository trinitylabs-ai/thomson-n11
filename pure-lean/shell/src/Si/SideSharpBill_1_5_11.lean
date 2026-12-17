import SideSharpBill_1_5_8
import SideSharpBill_1_8_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_5_11 : Int := summed amount_1_5_8 amount_1_8_11
theorem paid_1_5_11 : value 1 [g5,g6,g7,g8,g9,g10] amount_1_5_11 := merge paid_1_5_8 paid_1_8_11
#print axioms paid_1_5_11
end
end Thomson.Prism.Route.Cash73
