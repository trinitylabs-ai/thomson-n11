import SideSharpBill_0_8_9
import SideSharpBill_0_9_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_8_11 : Int := summed amount_0_8_9 amount_0_9_11
theorem paid_0_8_11 : value 0 [g8,g9,g10] amount_0_8_11 := merge paid_0_8_9 paid_0_9_11
#print axioms paid_0_8_11
end
end Thomson.Prism.Route.Cash73
