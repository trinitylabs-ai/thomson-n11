import ShellPhysicalKLT00Panel
namespace Thomson.PackedShell.T00
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk7_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R31.P R31.M 7) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk7_0_21
end Thomson.PackedShell.T00
