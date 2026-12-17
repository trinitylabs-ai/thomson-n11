import SideSharpJoin
import SideSharpBill_2_11_17
import SideSharpBill_2_17_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_11_23 : Int := summed amount_2_11_17 amount_2_17_23
theorem paid_2_11_23 : value 2 [g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] amount_2_11_23 :=
  joinList 2 [g11,g12,g13,g14,g15,g16] [g17,g18,g19,g20,g21,g22] [g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] amount_2_11_17 amount_2_17_23 amount_2_11_23
    paid_2_11_17 paid_2_17_23 rfl rfl
#print axioms paid_2_11_23
end
end Thomson.Prism.Route.Cash73
