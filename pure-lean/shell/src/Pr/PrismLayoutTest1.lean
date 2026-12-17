import PrismLayout1
import PrismFast
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
theorem ok : test base false = true := by decide +kernel
theorem pass0 : fastAim frozen base 0 g0 = true := by decide +kernel
#print axioms pass0
theorem pass1 : fastAim frozen base 1 g1 = true := by decide +kernel
#print axioms pass1
theorem pass2 : fastAim frozen base 2 g2 = true := by decide +kernel
#print axioms pass2
theorem route (i : I) : fastAim frozen base i (g i) = true := by
  rcases cases3 i with rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
end
end Thomson.Prism.Route.B1
