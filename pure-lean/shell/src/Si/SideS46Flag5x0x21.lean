import ShellPhysicalKLS46Panel
namespace Thomson.PackedShell.S46
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk5_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R14.P R14.M 5) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk5_0_21
end Thomson.PackedShell.S46
