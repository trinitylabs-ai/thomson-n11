import ShellPhysicalKLR00Panel
namespace Thomson.PackedShell.R00
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk8_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R32.P R32.M 8) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk8_0_21
end Thomson.PackedShell.R00
