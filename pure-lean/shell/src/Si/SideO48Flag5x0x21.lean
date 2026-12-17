import ShellPhysicalKLO48Panel
namespace Thomson.PackedShell.O48
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk5_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R25.P R25.M 5) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk5_0_21
end Thomson.PackedShell.O48
