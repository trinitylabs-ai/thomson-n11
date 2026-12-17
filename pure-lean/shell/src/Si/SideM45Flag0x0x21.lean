import ShellPhysicalKLM45Panel
namespace Thomson.PackedShell.M45
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk0_0_21 : foldAnd (fun j => (fun i => trial (signed R4.P R4.M 0) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk0_0_21
end Thomson.PackedShell.M45
