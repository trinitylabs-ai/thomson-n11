import SideFoldPieces
import SideI05Flag4x0x10
import SideI05Flag4x10x21
import ShellPhysicalKLI05Panel
namespace Thomson.PackedShell.I05
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
theorem chunk4_0_21 : foldAnd (fun j => (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 4) i)) (0+j)) 21 = true := SideFold.append (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 4) i)) 0 10 11 chunk4_0_10 chunk4_10_21
#print axioms chunk4_0_21
end Thomson.PackedShell.I05
