import ShellPhysicalKLI05Panel
namespace Thomson.PackedShell.I05
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk4_10_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 4) i)) (10+j)) 11 = true := by decide +kernel
#print axioms chunk4_10_21
end Thomson.PackedShell.I05
