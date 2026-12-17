import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_1_21_22 : Int := Int.ofNat (prismNat% 73009001002122)
theorem plan_1_21_22 : layout gPlan1 g21.terms blank (addr 1) = true := by decide +kernel
theorem paid_1_21_22 : value 1 [g21] amount_1_21_22 := by
  apply PackedPixel.paid (g:=gPlan1) (h:=hPlan1) plan_1_21_22 routeOK1
  decide +kernel
#print axioms paid_1_21_22
end
end Thomson.Prism.Route.Cash73
