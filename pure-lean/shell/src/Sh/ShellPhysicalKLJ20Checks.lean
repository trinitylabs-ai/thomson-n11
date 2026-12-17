import ShellPhysicalKLJ20
namespace Thomson.PackedShell.J20
open Convolution Stencil
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
#time theorem good_q : valid q = true := by decide +kernel
#time theorem good_sq : valid dq = true := by decide +kernel
#time theorem good_neg : valid neg = true := by decide +kernel
#time theorem sq_low : squareLo q dq = true := by decide +kernel
#time theorem sq_high : squareHi q dq = true := by decide +kernel
#time theorem price_low : lowPrice dq neg P = true := by decide +kernel
#time theorem price_high : highPrice dq neg M = true := by decide +kernel
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 20) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 15099495 false Broad20.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 15099495 true jet) := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.J20
