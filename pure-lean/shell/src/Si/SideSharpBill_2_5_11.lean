import SideSharpBill_2_5_8
import SideSharpBill_2_8_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_5_11 : Int := summed amount_2_5_8 amount_2_8_11
theorem paid_2_5_11 : value 2 [g5,g6,g7,g8,g9,g10] amount_2_5_11 := merge paid_2_5_8 paid_2_8_11
#print axioms paid_2_5_11
end
end Thomson.Prism.Route.Cash73
