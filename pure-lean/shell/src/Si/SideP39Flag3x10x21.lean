import ShellPhysicalKLP39Panel
namespace Thomson.PackedShell.P39
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk3_10_21 : foldAnd (fun j => (fun i => inside (((decode panel3)) i) (lane (signed P M 3) i)) (10+j)) 11 = true := by decide +kernel
#print axioms chunk3_10_21
end Thomson.PackedShell.P39
