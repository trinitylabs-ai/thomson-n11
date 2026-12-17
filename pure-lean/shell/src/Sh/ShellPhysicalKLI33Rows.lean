import SideFoldPieces
import SideI33Bounded
import SideI33Flag0x0x21
import SideI33Flag1x0x21
import SideI33Flag2x0x21
import SideI33Flag3x0x21
import SideI33Flag4x0x21
import SideI33Flag5x0x21
import SideI33Flag6x0x21
import SideI33Flag7x0x21
import SideI33Flag8x0x21
import SideI33Flag9x0x21
import SideI33Flag10x0x21
import SideI33Flag11x0x21
import SideI33Flag12x0x21
import SideI33Flag13x0x21
import SideI33Flag14x0x21
import SideI33Flag15x0x21
import ShellPhysicalKLI33Panel
namespace Thomson.PackedShell.I33
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed P M 1) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 1) i)) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 2) i guard) 21 chunk2_0_21
#time theorem row3 : enclosed (signed P M 3) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed P M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 4) i)) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 5) i guard) 21 chunk5_0_21
#time theorem row6 : enclosed (signed P M 6) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed P M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 8) i guard) 21 chunk8_0_21
#time theorem row9 : enclosed (signed P M 9) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed P M 11) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed P M 12) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed P M 14) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed P M 14) i)) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.I33
