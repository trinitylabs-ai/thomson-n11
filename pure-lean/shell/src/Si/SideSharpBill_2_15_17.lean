import SideSharpBill_2_15_16
import SideSharpBill_2_16_17
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_15_17 : Int := summed amount_2_15_16 amount_2_16_17
theorem paid_2_15_17 : value 2 [g15,g16] amount_2_15_17 := merge paid_2_15_16 paid_2_16_17
#print axioms paid_2_15_17
end
end Thomson.Prism.Route.Cash73
