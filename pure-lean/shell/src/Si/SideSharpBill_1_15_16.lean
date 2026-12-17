import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_15_16 : Int := Int.ofNat (prismNat% 73009001001516)
theorem plan_1_15_16 : layout gPlan1 g15.terms blank (addr 1) = true := by decide +kernel
theorem paid_1_15_16 : value 1 [g15] amount_1_15_16 := by
  apply PackedPixel.paid (g:=gPlan1) (h:=hPlan1) plan_1_15_16 routeOK1
  decide +kernel
#print axioms paid_1_15_16
end
end Thomson.Prism.Route.Cash73
