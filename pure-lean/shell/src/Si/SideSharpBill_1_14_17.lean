import SideSharpBill_1_14_15
import SideSharpBill_1_15_17
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_14_17 : Int := summed amount_1_14_15 amount_1_15_17
theorem paid_1_14_17 : value 1 [g14,g15,g16] amount_1_14_17 := merge paid_1_14_15 paid_1_15_17
#print axioms paid_1_14_17
end
end Thomson.Prism.Route.Cash73
