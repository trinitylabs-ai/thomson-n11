import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_3_4 : Int := Int.ofNat (prismNat% 73009001000304)
theorem plan_1_3_4 : layout gPlan1 g3.terms blank (addr 1) = true := by decide +kernel
theorem paid_1_3_4 : value 1 [g3] amount_1_3_4 := by
  apply PackedPixel.paid (g:=gPlan1) (h:=hPlan1) plan_1_3_4 routeOK1
  decide +kernel
#print axioms paid_1_3_4
end
end Thomson.Prism.Route.Cash73
