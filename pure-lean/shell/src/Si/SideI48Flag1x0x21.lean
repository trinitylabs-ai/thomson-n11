import ShellPhysicalKLI48Panel
namespace Thomson.PackedShell.I48
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk1_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R1.P R1.M 1) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk1_0_21
end Thomson.PackedShell.I48
