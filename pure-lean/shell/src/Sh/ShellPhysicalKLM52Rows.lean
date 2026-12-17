import SideFoldPieces
import SideM52Bounded
import SideM52Flag0x0x21
import SideM52Flag1x0x21
import SideM52Flag2x0x21
import SideM52Flag3x0x21
import SideM52Flag4x0x21
import SideM52Flag5x0x21
import SideM52Flag6x0x21
import SideM52Flag7x0x21
import SideM52Flag8x0x21
import SideM52Flag9x0x21
import SideM52Flag10x0x21
import SideM52Flag11x0x21
import SideM52Flag12x0x21
import SideM52Flag13x0x21
import SideM52Flag14x0x21
import SideM52Flag15x0x21
import ShellPhysicalKLM52Panel
namespace Thomson.PackedShell.M52
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R1.P R1.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R1.P R1.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R2.P R2.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R4.P R4.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R4.P R4.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R6.P R6.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R6.P R6.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R2.P R2.M 4) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R8.P R8.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R8.P R8.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R10.P R10.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R10.P R10.M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R11.P R11.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R11.P R11.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R13.P R13.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R13.P R13.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R15.P R15.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R15.P R15.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R17.P R17.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R17.P R17.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R2.P R2.M 11) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R19.P R19.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R19.P R19.M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R11.P R11.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R11.P R11.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R2.P R2.M 14) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R21.P R21.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R21.P R21.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M52
