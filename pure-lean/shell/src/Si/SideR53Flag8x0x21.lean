import ShellPhysicalKLR53Panel
namespace Thomson.PackedShell.R53
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk8_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R28.P R28.M 8) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk8_0_21
end Thomson.PackedShell.R53
