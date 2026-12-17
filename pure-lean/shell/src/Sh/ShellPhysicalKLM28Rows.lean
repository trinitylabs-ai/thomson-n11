import SideFoldPieces
import SideM28Bounded
import SideM28Flag0x0x21
import SideM28Flag1x0x21
import SideM28Flag2x0x21
import SideM28Flag3x0x21
import SideM28Flag4x0x21
import SideM28Flag5x0x21
import SideM28Flag6x0x21
import SideM28Flag7x0x21
import SideM28Flag8x0x21
import SideM28Flag9x0x21
import SideM28Flag10x0x21
import SideM28Flag11x0x21
import SideM28Flag12x0x21
import SideM28Flag13x0x21
import SideM28Flag14x0x21
import SideM28Flag15x0x21
import ShellPhysicalKLM28Panel
namespace Thomson.PackedShell.M28
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R3.P R3.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R2.P R2.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R3.P R3.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R5.P R5.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R5.P R5.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R8.P R8.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R8.P R8.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R3.P R3.M 5) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R10.P R10.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R10.P R10.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R3.P R3.M 7) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R3.P R3.M 8) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R12.P R12.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R12.P R12.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R3.P R3.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R15.P R15.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R15.P R15.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R17.P R17.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R17.P R17.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R3.P R3.M 13) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R19.P R19.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R19.P R19.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R3.P R3.M 15) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R3.P R3.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M28
