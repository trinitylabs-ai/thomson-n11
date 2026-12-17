import ShellPhysicalKLR22Panel
namespace Thomson.PackedShell.R22
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk12_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R27.P R27.M 12) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk12_0_21
end Thomson.PackedShell.R22
