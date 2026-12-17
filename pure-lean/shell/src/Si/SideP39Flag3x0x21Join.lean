import SideFoldPieces
import SideP39Flag3x0x10
import SideP39Flag3x10x21
import ShellPhysicalKLP39Panel
namespace Thomson.PackedShell.P39
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk3_0_21 : foldAnd (fun j => (fun i => inside (((decode panel3)) i) (lane (signed P M 3) i)) (0+j)) 21 = true := SideFold.append (fun i => inside (((decode panel3)) i) (lane (signed P M 3) i)) 0 10 11 chunk3_0_10 chunk3_10_21
#print axioms chunk3_0_21
end Thomson.PackedShell.P39
