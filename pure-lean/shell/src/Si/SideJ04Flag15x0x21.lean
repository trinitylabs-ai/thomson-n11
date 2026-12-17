import ShellPhysicalKLJ04Panel
namespace Thomson.PackedShell.J04
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk15_0_21 : foldAnd (fun j => (fun i => trial (signed R3.P R3.M 15) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk15_0_21
end Thomson.PackedShell.J04
