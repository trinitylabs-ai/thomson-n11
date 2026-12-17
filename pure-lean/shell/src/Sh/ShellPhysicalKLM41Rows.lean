import SideFoldPieces
import SideM41Bounded
import SideM41Flag0x0x21
import SideM41Flag1x0x21
import SideM41Flag2x0x21
import SideM41Flag3x0x21
import SideM41Flag4x0x21
import SideM41Flag5x0x21
import SideM41Flag6x0x21
import SideM41Flag7x0x21
import SideM41Flag8x0x21
import SideM41Flag9x0x21
import SideM41Flag10x0x21
import SideM41Flag11x0x21
import SideM41Flag12x0x21
import SideM41Flag13x0x21
import SideM41Flag14x0x21
import SideM41Flag15x0x21
import ShellPhysicalKLM41Panel
namespace Thomson.PackedShell.M41
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R1.P R1.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed R1.P R1.M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 1) i guard) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R3.P R3.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 2) i)) 21 chunk2_0_21
#time theorem row3 : foldAnd (fun i => trial (signed R1.P R1.M 3) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 3) i guard) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed R1.P R1.M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 4) i guard) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed R1.P R1.M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 5) i guard) 21 chunk5_0_21
#time theorem row6 : foldAnd (fun i => trial (signed R1.P R1.M 6) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 6) i guard) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R1.P R1.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R5.P R5.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R5.P R5.M 8) i)) 21 chunk8_0_21
#time theorem row9 : foldAnd (fun i => trial (signed R1.P R1.M 9) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 9) i guard) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R1.P R1.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed R1.P R1.M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 11) i guard) 21 chunk11_0_21
#time theorem row12 : foldAnd (fun i => trial (signed R1.P R1.M 12) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 12) i guard) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R1.P R1.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed R1.P R1.M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 14) i guard) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed R1.P R1.M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M41
