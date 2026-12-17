import SideSharpBill_1_0_5
import SideSharpBill_1_5_11
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_0_11 : Int := summed amount_1_0_5 amount_1_5_11
theorem paid_1_0_11 : value 1 [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10] amount_1_0_11 := merge paid_1_0_5 paid_1_5_11
#print axioms paid_1_0_11
end
end Thomson.Prism.Route.Cash73
