import SideSharpBill_1_17_20
import SideSharpBill_1_20_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_17_23 : Int := summed amount_1_17_20 amount_1_20_23
theorem paid_1_17_23 : value 1 [g17,g18,g19,g20,g21,g22] amount_1_17_23 := merge paid_1_17_20 paid_1_20_23
#print axioms paid_1_17_23
end
end Thomson.Prism.Route.Cash73
