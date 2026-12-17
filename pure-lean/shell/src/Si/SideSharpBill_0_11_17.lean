import SideSharpBill_0_11_14
import SideSharpBill_0_14_17
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_11_17 : Int := summed amount_0_11_14 amount_0_14_17
theorem paid_0_11_17 : value 0 [g11,g12,g13,g14,g15,g16] amount_0_11_17 := merge paid_0_11_14 paid_0_14_17
#print axioms paid_0_11_17
end
end Thomson.Prism.Route.Cash73
