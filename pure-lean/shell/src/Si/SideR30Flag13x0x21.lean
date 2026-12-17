import ShellPhysicalKLR30Panel
namespace Thomson.PackedShell.R30
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk13_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R70.P R70.M 13) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk13_0_21
end Thomson.PackedShell.R30
