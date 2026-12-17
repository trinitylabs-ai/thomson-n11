import SideFoldPieces
import SideM37Bounded
import SideM37Flag0x0x21
import SideM37Flag1x0x21
import SideM37Flag2x0x21
import SideM37Flag3x0x21
import SideM37Flag4x0x21
import SideM37Flag5x0x21
import SideM37Flag6x0x21
import SideM37Flag7x0x21
import SideM37Flag8x0x21
import SideM37Flag9x0x21
import SideM37Flag10x0x21
import SideM37Flag11x0x21
import SideM37Flag12x0x21
import SideM37Flag13x0x21
import SideM37Flag14x0x21
import SideM37Flag15x0x21
import ShellPhysicalKLM37Panel
namespace Thomson.PackedShell.M37
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R1.P R1.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R1.P R1.M 0) i)) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed R3.P R3.M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 1) i guard) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R7.P R7.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R7.P R7.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R8.P R8.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R8.P R8.M 3) i)) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed R3.P R3.M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 4) i guard) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R10.P R10.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R10.P R10.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R8.P R8.M 6) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R8.P R8.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R12.P R12.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R12.P R12.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R15.P R15.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R15.P R15.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R8.P R8.M 9) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R8.P R8.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R17.P R17.M 10) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R17.P R17.M 10) i)) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed R3.P R3.M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 11) i guard) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R8.P R8.M 12) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R8.P R8.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R19.P R19.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R19.P R19.M 13) i)) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed R3.P R3.M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 14) i guard) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R21.P R21.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R21.P R21.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M37
