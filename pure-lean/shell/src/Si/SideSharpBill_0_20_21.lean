import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_0_20_21 : Int := Int.ofNat (prismNat% 73009000002021)
theorem plan_0_20_21 : layout gPlan0 g20.terms blank (addr 0) = true := by decide +kernel
theorem paid_0_20_21 : value 0 [g20] amount_0_20_21 := by
  apply PackedPixel.paid (g:=gPlan0) (h:=hPlan0) plan_0_20_21 routeOK0
  decide +kernel
#print axioms paid_0_20_21
end
end Thomson.Prism.Route.Cash73
