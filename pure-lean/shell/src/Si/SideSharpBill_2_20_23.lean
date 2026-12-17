import SideSharpBill_2_20_21
import SideSharpBill_2_21_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_20_23 : Int := summed amount_2_20_21 amount_2_21_23
theorem paid_2_20_23 : value 2 [g20,g21,g22] amount_2_20_23 := merge paid_2_20_21 paid_2_21_23
#print axioms paid_2_20_23
end
end Thomson.Prism.Route.Cash73
