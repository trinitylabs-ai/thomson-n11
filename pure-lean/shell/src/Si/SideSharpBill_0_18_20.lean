import SideSharpBill_0_18_19
import SideSharpBill_0_19_20
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_18_20 : Int := summed amount_0_18_19 amount_0_19_20
theorem paid_0_18_20 : value 0 [g18,g19] amount_0_18_20 := merge paid_0_18_19 paid_0_19_20
#print axioms paid_0_18_20
end
end Thomson.Prism.Route.Cash73
