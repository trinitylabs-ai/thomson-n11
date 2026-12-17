import SideSharpBill_2_0_2
import SideSharpBill_2_2_5
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_0_5 : Int := summed amount_2_0_2 amount_2_2_5
theorem paid_2_0_5 : value 2 [g0,g1,g2,g3,g4] amount_2_0_5 := merge paid_2_0_2 paid_2_2_5
#print axioms paid_2_0_5
end
end Thomson.Prism.Route.Cash73
