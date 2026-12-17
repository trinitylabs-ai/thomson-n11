import SideFoldPieces
import SideS42Bounded
import SideS42Flag0x0x21
import SideS42Flag1x0x21
import SideS42Flag2x0x21
import SideS42Flag3x0x21
import SideS42Flag4x0x21
import SideS42Flag5x0x21
import SideS42Flag6x0x21
import SideS42Flag7x0x21
import SideS42Flag8x0x21
import SideS42Flag9x0x21
import SideS42Flag10x0x21
import SideS42Flag11x0x21
import SideS42Flag12x0x21
import SideS42Flag13x0x21
import SideS42Flag14x0x21
import SideS42Flag15x0x21
import ShellPhysicalKLS42Panel
namespace Thomson.PackedShell.S42
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R0.P R0.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed R0.P R0.M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 1) i guard) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed R0.P R0.M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 2) i guard) 21 chunk2_0_21
#time theorem row3 : foldAnd (fun i => trial (signed R0.P R0.M 3) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 3) i guard) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed R0.P R0.M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 4) i guard) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R0.P R0.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 5) i)) 21 chunk5_0_21
#time theorem row6 : foldAnd (fun i => trial (signed R0.P R0.M 6) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 6) i guard) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R0.P R0.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed R0.P R0.M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 8) i guard) 21 chunk8_0_21
#time theorem row9 : foldAnd (fun i => trial (signed R0.P R0.M 9) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 9) i guard) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R0.P R0.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed R0.P R0.M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 11) i guard) 21 chunk11_0_21
#time theorem row12 : foldAnd (fun i => trial (signed R0.P R0.M 12) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 12) i guard) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R0.P R0.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed R0.P R0.M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 14) i guard) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R0.P R0.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.S42
