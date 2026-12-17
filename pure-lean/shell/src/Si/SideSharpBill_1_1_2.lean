import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_1_2 : Int := Int.ofNat (prismNat% 73009001000102)
theorem plan_1_1_2 : layout gPlan1 g1.terms blank (addr 1) = true := by decide +kernel
theorem paid_1_1_2 : value 1 [g1] amount_1_1_2 := by
  apply PackedPixel.paid (g:=gPlan1) (h:=hPlan1) plan_1_1_2 routeOK1
  decide +kernel
#print axioms paid_1_1_2
end
end Thomson.Prism.Route.Cash73
