import SideSharpBill_0_12_13
import SideSharpBill_0_13_14
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_12_14 : Int := summed amount_0_12_13 amount_0_13_14
theorem paid_0_12_14 : value 0 [g12,g13] amount_0_12_14 := merge paid_0_12_13 paid_0_13_14
#print axioms paid_0_12_14
end
end Thomson.Prism.Route.Cash73
