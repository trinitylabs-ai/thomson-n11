import ShellPhysicalKLO04Panel
namespace Thomson.PackedShell.O04
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk10_0_21 : foldAnd (fun j => (fun i => trial (signed R14.P R14.M 10) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk10_0_21
end Thomson.PackedShell.O04
