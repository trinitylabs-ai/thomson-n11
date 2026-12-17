import ShellPhysicalKLO29Panel
namespace Thomson.PackedShell.O29
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk2_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R10.P R10.M 2) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk2_0_21
end Thomson.PackedShell.O29
