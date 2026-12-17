import SideFoldPieces
import SideI14Flag0x0x5
import SideI14Flag0x5x10
import ShellPhysicalKLI14Panel
namespace Thomson.PackedShell.I14
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk0_0_10 : foldAnd (fun j => (fun i => trial (signed P M 0) i guard) (0+j)) 10 = true := SideFold.append (fun i => trial (signed P M 0) i guard) 0 5 5 chunk0_0_5 chunk0_5_10
#print axioms chunk0_0_10
end Thomson.PackedShell.I14
