import SideFoldPieces
import SideS26Bounded
import SideS26Flag0x0x21
import SideS26Flag1x0x21
import SideS26Flag2x0x21
import SideS26Flag3x0x21
import SideS26Flag4x0x21
import SideS26Flag5x0x21
import SideS26Flag6x0x21
import SideS26Flag7x0x21
import SideS26Flag8x0x21
import SideS26Flag9x0x21
import SideS26Flag10x0x21
import SideS26Flag11x0x21
import SideS26Flag12x0x21
import SideS26Flag13x0x21
import SideS26Flag14x0x21
import SideS26Flag15x0x21
import ShellPhysicalKLS26Panel
namespace Thomson.PackedShell.S26
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R1.P R1.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R1.P R1.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R8.P R8.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R8.P R8.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R11.P R11.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R11.P R11.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R18.P R18.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R18.P R18.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R25.P R25.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R25.P R25.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R28.P R28.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R28.P R28.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R35.P R35.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R35.P R35.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R41.P R41.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R41.P R41.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R44.P R44.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R44.P R44.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R52.P R52.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R52.P R52.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R55.P R55.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R55.P R55.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R57.P R57.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R57.P R57.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R69.P R69.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R69.P R69.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R75.P R75.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R75.P R75.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R80.P R80.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R80.P R80.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R83.P R83.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R83.P R83.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.S26
