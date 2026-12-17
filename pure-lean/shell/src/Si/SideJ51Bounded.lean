import ShellPhysicalKLJ51Panel
namespace Thomson.PackedShell.J51
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem boundedP : foldAnd (fitsCheck P) 21 = true := by decide +kernel
#time theorem boundedM : foldAnd (fitsCheck M) 21 = true := by decide +kernel
#print axioms boundedM
end Thomson.PackedShell.J51
