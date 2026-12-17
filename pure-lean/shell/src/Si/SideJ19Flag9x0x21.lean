import ShellPhysicalKLJ19Panel
namespace Thomson.PackedShell.J19
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk9_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R11.P R11.M 9) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk9_0_21
end Thomson.PackedShell.J19
