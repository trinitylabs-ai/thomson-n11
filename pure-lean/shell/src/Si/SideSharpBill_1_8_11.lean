import SideSharpBill_1_8_9
import SideSharpBill_1_9_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_8_11 : Int := summed amount_1_8_9 amount_1_9_11
theorem paid_1_8_11 : value 1 [g8,g9,g10] amount_1_8_11 := merge paid_1_8_9 paid_1_9_11
#print axioms paid_1_8_11
end
end Thomson.Prism.Route.Cash73
