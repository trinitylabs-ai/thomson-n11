import SideSharpBill_0_6_7
import SideSharpBill_0_7_8
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_6_8 : Int := summed amount_0_6_7 amount_0_7_8
theorem paid_0_6_8 : value 0 [g6,g7] amount_0_6_8 := merge paid_0_6_7 paid_0_7_8
#print axioms paid_0_6_8
end
end Thomson.Prism.Route.Cash73
