import SideSharpBill_0_3_4
import SideSharpBill_0_4_5
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_3_5 : Int := summed amount_0_3_4 amount_0_4_5
theorem paid_0_3_5 : value 0 [g3,g4] amount_0_3_5 := merge paid_0_3_4 paid_0_4_5
#print axioms paid_0_3_5
end
end Thomson.Prism.Route.Cash73
