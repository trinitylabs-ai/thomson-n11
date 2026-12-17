import ShellPhysicalKLC02
namespace Thomson.PackedShell.P02
open Convolution
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 13000000
#time theorem good_q : valid q = true := by decide +kernel
#time theorem good_sq : valid dq = true := by decide +kernel
#time theorem good_neg : valid neg = true := by decide +kernel
#time theorem sq_low : squareLo q dq = true := by decide +kernel
#time theorem sq_high : squareHi q dq = true := by decide +kernel
#print axioms sq_low
#print axioms sq_high
end Thomson.PackedShell.P02
