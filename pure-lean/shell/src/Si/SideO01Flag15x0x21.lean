import ShellPhysicalKLO01Panel
namespace Thomson.PackedShell.O01
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk15_0_21 : foldAnd (fun j => (fun i => trial (signed R14.P R14.M 15) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk15_0_21
end Thomson.PackedShell.O01
