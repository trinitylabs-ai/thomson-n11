import SideSharpBill_1_5_6
import SideSharpBill_1_6_8
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_5_8 : Int := summed amount_1_5_6 amount_1_6_8
theorem paid_1_5_8 : value 1 [g5,g6,g7] amount_1_5_8 := merge paid_1_5_6 paid_1_6_8
#print axioms paid_1_5_8
end
end Thomson.Prism.Route.Cash73
