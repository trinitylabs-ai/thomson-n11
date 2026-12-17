import SideFoldPieces
import SideJ20Bounded
import SideJ20Flag0x0x21
import SideJ20Flag1x0x21
import SideJ20Flag2x0x21
import SideJ20Flag3x0x21
import SideJ20Flag4x0x21
import SideJ20Flag5x0x21
import SideJ20Flag6x0x21
import SideJ20Flag7x0x21
import SideJ20Flag8x0x21
import SideJ20Flag9x0x21
import SideJ20Flag10x0x21
import SideJ20Flag11x0x21
import SideJ20Flag12x0x21
import SideJ20Flag13x0x21
import SideJ20Flag14x0x21
import SideJ20Flag15x0x21
import ShellPhysicalKLJ20Panel
namespace Thomson.PackedShell.J20
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 0) i guard) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed P M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 1) i guard) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 2) i guard) 21 chunk2_0_21
#time theorem row3 : foldAnd (fun i => trial (signed P M 3) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 3) i guard) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed P M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 4) i guard) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 5) i guard) 21 chunk5_0_21
#time theorem row6 : foldAnd (fun i => trial (signed P M 6) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 6) i guard) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed P M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 8) i guard) 21 chunk8_0_21
#time theorem row9 : foldAnd (fun i => trial (signed P M 9) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 9) i guard) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 10) i guard) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed P M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 11) i guard) 21 chunk11_0_21
#time theorem row12 : foldAnd (fun i => trial (signed P M 12) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 12) i guard) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 13) i guard) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed P M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 14) i guard) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.J20
