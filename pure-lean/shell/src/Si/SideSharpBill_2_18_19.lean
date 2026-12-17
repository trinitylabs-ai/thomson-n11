import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_18_19 : Int := Int.ofNat (prismNat% 73009002001819)
theorem plan_2_18_19 : layout gPlan2 g18.terms blank (addr 2) = true := by decide +kernel
theorem paid_2_18_19 : value 2 [g18] amount_2_18_19 := by
  apply PackedPixel.paid (g:=gPlan2) (h:=hPlan2) plan_2_18_19 routeOK2
  decide +kernel
#print axioms paid_2_18_19
end
end Thomson.Prism.Route.Cash73
