import ShellPhysicalKLR26Panel
namespace Thomson.PackedShell.R26
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk3_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R19.P R19.M 3) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk3_0_21
end Thomson.PackedShell.R26
