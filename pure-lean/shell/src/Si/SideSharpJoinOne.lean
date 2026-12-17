import SideSharpJoin
import SideSharpBill_0_0_11
import SideSharpBill_0_11_23
namespace Thomson.Prism.Route.Cash73
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_0_23 : Int := summed amount_0_0_11 amount_0_11_23
theorem paid_0_0_23 : value 0 [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] amount_0_0_23 :=
  joinList 0 [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10] [g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22] amount_0_0_11 amount_0_11_23 amount_0_0_23
    paid_0_0_11 paid_0_11_23 rfl rfl
#print axioms paid_0_0_23
end
end Thomson.Prism.Route.Cash73
