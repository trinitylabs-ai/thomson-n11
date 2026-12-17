import SideSharpBill_1_9_10
import SideSharpBill_1_10_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_9_11 : Int := summed amount_1_9_10 amount_1_10_11
theorem paid_1_9_11 : value 1 [g9,g10] amount_1_9_11 := merge paid_1_9_10 paid_1_10_11
#print axioms paid_1_9_11
end
end Thomson.Prism.Route.Cash73
