import SideSharpBill_0_11_12
import SideSharpBill_0_12_14
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_11_14 : Int := summed amount_0_11_12 amount_0_12_14
theorem paid_0_11_14 : value 0 [g11,g12,g13] amount_0_11_14 := merge paid_0_11_12 paid_0_12_14
#print axioms paid_0_11_14
end
end Thomson.Prism.Route.Cash73
