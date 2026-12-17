import ShellPhysicalKLM49Panel
namespace Thomson.PackedShell.M49
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk13_0_21 : foldAnd (fun j => (fun i => trial (signed R10.P R10.M 13) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk13_0_21
end Thomson.PackedShell.M49
