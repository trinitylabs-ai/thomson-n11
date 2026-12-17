import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_21_22 : Int := Int.ofNat (prismNat% 73009002002122)
theorem plan_2_21_22 : layout gPlan2 g21.terms blank (addr 2) = true := by decide +kernel
theorem paid_2_21_22 : value 2 [g21] amount_2_21_22 := by
  apply PackedPixel.paid (g:=gPlan2) (h:=hPlan2) plan_2_21_22 routeOK2
  decide +kernel
#print axioms paid_2_21_22
end
end Thomson.Prism.Route.Cash73
