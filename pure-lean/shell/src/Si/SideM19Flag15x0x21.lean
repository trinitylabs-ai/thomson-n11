import ShellPhysicalKLM19Panel
namespace Thomson.PackedShell.M19
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk15_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R39.P R39.M 15) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk15_0_21
end Thomson.PackedShell.M19
