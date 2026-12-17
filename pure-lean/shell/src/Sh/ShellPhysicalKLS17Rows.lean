import SideFoldPieces
import SideS17Bounded
import SideS17Flag0x0x21
import SideS17Flag1x0x21
import SideS17Flag2x0x21
import SideS17Flag3x0x21
import SideS17Flag4x0x21
import SideS17Flag5x0x21
import SideS17Flag6x0x21
import SideS17Flag7x0x21
import SideS17Flag8x0x21
import SideS17Flag9x0x21
import SideS17Flag10x0x21
import SideS17Flag11x0x21
import SideS17Flag12x0x21
import SideS17Flag13x0x21
import SideS17Flag14x0x21
import SideS17Flag15x0x21
import ShellPhysicalKLS17Panel
namespace Thomson.PackedShell.S17
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R1.P R1.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R1.P R1.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R3.P R3.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R3.P R3.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R7.P R7.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R7.P R7.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R13.P R13.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R13.P R13.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R14.P R14.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R14.P R14.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R17.P R17.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R17.P R17.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R24.P R24.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R24.P R24.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R26.P R26.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R26.P R26.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R36.P R36.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R36.P R36.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R40.P R40.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R40.P R40.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R42.P R42.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R42.P R42.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R44.P R44.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R44.P R44.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R50.P R50.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R50.P R50.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R52.P R52.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R52.P R52.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R54.P R54.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R54.P R54.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R56.P R56.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R56.P R56.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.S17
