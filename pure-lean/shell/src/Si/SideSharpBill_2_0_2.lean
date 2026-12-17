import SideSharpBill_2_0_1
import SideSharpBill_2_1_2
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_0_2 : Int := summed amount_2_0_1 amount_2_1_2
theorem paid_2_0_2 : value 2 [g0,g1] amount_2_0_2 := merge paid_2_0_1 paid_2_1_2
#print axioms paid_2_0_2
end
end Thomson.Prism.Route.Cash73
