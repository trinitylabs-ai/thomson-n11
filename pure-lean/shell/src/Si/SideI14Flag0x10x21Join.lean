import SideFoldPieces
import SideI14Flag0x10x15
import SideI14Flag0x15x21
import ShellPhysicalKLI14Panel
namespace Thomson.PackedShell.I14
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk0_10_21 : foldAnd (fun j => (fun i => trial (signed P M 0) i guard) (10+j)) 11 = true := SideFold.append (fun i => trial (signed P M 0) i guard) 10 5 6 chunk0_10_15 chunk0_15_21
#print axioms chunk0_10_21
end Thomson.PackedShell.I14
