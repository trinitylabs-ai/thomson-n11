import SideSharpBill_2_12_13
import SideSharpBill_2_13_14
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_12_14 : Int := summed amount_2_12_13 amount_2_13_14
theorem paid_2_12_14 : value 2 [g12,g13] amount_2_12_14 := merge paid_2_12_13 paid_2_13_14
#print axioms paid_2_12_14
end
end Thomson.Prism.Route.Cash73
