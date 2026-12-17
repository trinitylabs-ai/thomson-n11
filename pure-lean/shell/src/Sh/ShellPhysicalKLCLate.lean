import ShellPhysicalKLC02
import ShellPhysicalKLP02
namespace Thomson.PackedShell.P02
open Convolution
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 13000000
#time theorem price_low : lowPrice dq neg P = true := by decide +kernel
#time theorem price_high : highPrice dq neg M = true := by decide +kernel
#print axioms price_low
#print axioms price_high
end Thomson.PackedShell.P02
