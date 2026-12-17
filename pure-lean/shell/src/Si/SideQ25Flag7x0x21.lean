import ShellPhysicalKLQ25Panel
namespace Thomson.PackedShell.Q25
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk7_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R27.P R27.M 7) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk7_0_21
end Thomson.PackedShell.Q25
