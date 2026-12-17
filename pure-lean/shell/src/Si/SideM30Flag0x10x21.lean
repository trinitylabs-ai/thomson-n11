import ShellPhysicalKLM30Panel
namespace Thomson.PackedShell.M30
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk0_10_21 : foldAnd (fun j => (fun i => trial (signed R5.P R5.M 0) i guard) (10+j)) 11 = true := by decide +kernel
#print axioms chunk0_10_21
end Thomson.PackedShell.M30
