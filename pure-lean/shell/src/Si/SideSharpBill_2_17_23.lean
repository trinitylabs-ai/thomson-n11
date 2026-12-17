import SideSharpBill_2_17_20
import SideSharpBill_2_20_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_17_23 : Int := summed amount_2_17_20 amount_2_20_23
theorem paid_2_17_23 : value 2 [g17,g18,g19,g20,g21,g22] amount_2_17_23 := merge paid_2_17_20 paid_2_20_23
#print axioms paid_2_17_23
end
end Thomson.Prism.Route.Cash73
