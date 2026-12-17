import ShellPhysicalKLM52Panel
namespace Thomson.PackedShell.M52
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk10_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R17.P R17.M 10) i)) (0+j)) 21 = true := by decide +kernel
#print axioms chunk10_0_21
end Thomson.PackedShell.M52
