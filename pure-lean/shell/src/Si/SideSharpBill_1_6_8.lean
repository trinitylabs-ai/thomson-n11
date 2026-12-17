import SideSharpBill_1_6_7
import SideSharpBill_1_7_8
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_6_8 : Int := summed amount_1_6_7 amount_1_7_8
theorem paid_1_6_8 : value 1 [g6,g7] amount_1_6_8 := merge paid_1_6_7 paid_1_7_8
#print axioms paid_1_6_8
end
end Thomson.Prism.Route.Cash73
