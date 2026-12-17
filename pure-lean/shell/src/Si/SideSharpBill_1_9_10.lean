import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_9_10 : Int := Int.ofNat (prismNat% 73009001000910)
theorem plan_1_9_10 : layout gPlan1 g9.terms blank (addr 1) = true := by decide +kernel
theorem paid_1_9_10 : value 1 [g9] amount_1_9_10 := by
  apply PackedPixel.paid (g:=gPlan1) (h:=hPlan1) plan_1_9_10 routeOK1
  decide +kernel
#print axioms paid_1_9_10
end
end Thomson.Prism.Route.Cash73
