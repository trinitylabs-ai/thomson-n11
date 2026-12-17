import SideSharpBill_0_11_17
import SideSharpBill_0_17_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_11_23 : Int := summed amount_0_11_17 amount_0_17_23
theorem paid_0_11_23 : value 0 [g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] amount_0_11_23 := merge paid_0_11_17 paid_0_17_23
#print axioms paid_0_11_23
end
end Thomson.Prism.Route.Cash73
