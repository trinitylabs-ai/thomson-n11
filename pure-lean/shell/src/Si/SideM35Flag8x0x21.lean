import ShellPhysicalKLM35Panel
namespace Thomson.PackedShell.M35
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk8_0_21 : foldAnd (fun j => (fun i => trial (signed R22.P R22.M 8) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk8_0_21
end Thomson.PackedShell.M35
