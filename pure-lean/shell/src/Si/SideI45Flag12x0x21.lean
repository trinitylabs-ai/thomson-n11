import ShellPhysicalKLI45Panel
namespace Thomson.PackedShell.I45
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk12_0_21 : foldAnd (fun j => (fun i => trial (signed R1.P R1.M 12) i guard) (0+j)) 21 = true := by decide +kernel
#print axioms chunk12_0_21
end Thomson.PackedShell.I45
