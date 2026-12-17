import SideFoldPieces
import SideI04Bounded
import SideI04Flag0x0x21
import SideI04Flag1x0x21
import SideI04Flag2x0x21
import SideI04Flag3x0x21
import SideI04Flag4x0x21
import SideI04Flag5x0x21
import SideI04Flag6x0x21
import SideI04Flag7x0x21
import SideI04Flag8x0x21
import SideI04Flag9x0x21
import SideI04Flag10x0x21
import SideI04Flag11x0x21
import SideI04Flag12x0x21
import SideI04Flag13x0x21
import SideI04Flag14x0x21
import SideI04Flag15x0x21
import ShellPhysicalKLI04Panel
namespace Thomson.PackedShell.I04
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 0) i guard) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed R1.P R1.M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 1) i guard) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 2) i guard) 21 chunk2_0_21
#time theorem row3 : foldAnd (fun i => trial (signed R0.P R0.M 3) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 3) i guard) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed R2.P R2.M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed R2.P R2.M 4) i guard) 21 chunk4_0_21
#time theorem row5 : enclosed (signed P M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 5) i)) 21 chunk5_0_21
#time theorem row6 : foldAnd (fun i => trial (signed R0.P R0.M 6) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 6) i guard) 21 chunk6_0_21
#time theorem row7 : enclosed (signed P M 7) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 7) i)) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 8) i guard) 21 chunk8_0_21
#time theorem row9 : foldAnd (fun i => trial (signed R0.P R0.M 9) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 9) i guard) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 10) i guard) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed R3.P R3.M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 11) i guard) 21 chunk11_0_21
#time theorem row12 : foldAnd (fun i => trial (signed R0.P R0.M 12) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 12) i guard) 21 chunk12_0_21
#time theorem row13 : enclosed (signed P M 13) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 13) i)) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed R4.P R4.M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed R4.P R4.M 14) i guard) 21 chunk14_0_21
#time theorem row15 : enclosed (signed P M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.I04
