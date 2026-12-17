import SideFoldPieces
import SideM30Flag0x0x10
import SideM30Flag0x10x21
import ShellPhysicalKLM30Panel
namespace Thomson.PackedShell.M30
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk0_0_21 : foldAnd (fun j => (fun i => trial (signed R5.P R5.M 0) i guard) (0+j)) 21 = true := SideFold.append (fun i => trial (signed R5.P R5.M 0) i guard) 0 10 11 chunk0_0_10 chunk0_10_21
#print axioms chunk0_0_21
end Thomson.PackedShell.M30
