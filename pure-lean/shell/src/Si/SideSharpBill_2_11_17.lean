import SideSharpBill_2_11_14
import SideSharpBill_2_14_17
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_11_17 : Int := summed amount_2_11_14 amount_2_14_17
theorem paid_2_11_17 : value 2 [g11,g12,g13,g14,g15,g16] amount_2_11_17 := merge paid_2_11_14 paid_2_14_17
#print axioms paid_2_11_17
end
end Thomson.Prism.Route.Cash73
