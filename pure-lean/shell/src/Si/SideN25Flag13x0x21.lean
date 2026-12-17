import ShellPhysicalKLN25Panel
namespace Thomson.PackedShell.N25
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk13_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R22.P R22.M 13) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk13_0_21
end Thomson.PackedShell.N25
