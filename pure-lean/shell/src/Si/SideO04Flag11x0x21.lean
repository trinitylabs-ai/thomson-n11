import ShellPhysicalKLO04Panel
namespace Thomson.PackedShell.O04
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk11_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R18.P R18.M 11) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk11_0_21
end Thomson.PackedShell.O04
