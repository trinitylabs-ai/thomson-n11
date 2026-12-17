import ShellPhysicalKLO29Panel
namespace Thomson.PackedShell.O29
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk14_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R53.P R53.M 14) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk14_0_21
end Thomson.PackedShell.O29
