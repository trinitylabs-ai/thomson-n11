import SideSharpFastPlans
import PrismLiteral
import PrismNarrow
namespace Thomson.Prism.Route.Cash73
open PackedPixel
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
def amount_2_4_5 : Int := Int.ofNat (prismNat% 73009002000405)
theorem plan_2_4_5 : layout gPlan2 g4.terms blank (addr 2) = true := by decide +kernel
theorem paid_2_4_5 : value 2 [g4] amount_2_4_5 := by
  apply PackedPixel.paid (g:=gPlan2) (h:=hPlan2) plan_2_4_5 routeOK2
  decide +kernel
#print axioms paid_2_4_5
end
end Thomson.Prism.Route.Cash73
