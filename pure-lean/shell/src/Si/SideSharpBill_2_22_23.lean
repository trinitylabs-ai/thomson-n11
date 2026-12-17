import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_22_23 : Int := Int.ofNat (prismNat% 73009002002223)
theorem plan_2_22_23 : layout gPlan2 g22.terms blank (addr 2) = true := by decide +kernel
theorem paid_2_22_23 : value 2 [g22] amount_2_22_23 := by
  apply PackedPixel.paid (g:=gPlan2) (h:=hPlan2) plan_2_22_23 routeOK2
  decide +kernel
#print axioms paid_2_22_23
end
end Thomson.Prism.Route.Cash73
