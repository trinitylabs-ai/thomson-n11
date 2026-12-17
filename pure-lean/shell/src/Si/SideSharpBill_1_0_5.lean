import SideSharpBill_1_0_2
import SideSharpBill_1_2_5
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_0_5 : Int := summed amount_1_0_2 amount_1_2_5
theorem paid_1_0_5 : value 1 [g0,g1,g2,g3,g4] amount_1_0_5 := merge paid_1_0_2 paid_1_2_5
#print axioms paid_1_0_5
end
end Thomson.Prism.Route.Cash73
