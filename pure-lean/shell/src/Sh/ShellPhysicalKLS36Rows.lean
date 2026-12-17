import SideFoldPieces
import SideS36Bounded
import SideS36Flag0x0x21
import SideS36Flag1x0x21
import SideS36Flag2x0x21
import SideS36Flag3x0x21
import SideS36Flag4x0x21
import SideS36Flag5x0x21
import SideS36Flag6x0x21
import SideS36Flag7x0x21
import SideS36Flag8x0x21
import SideS36Flag9x0x21
import SideS36Flag10x0x21
import SideS36Flag11x0x21
import SideS36Flag12x0x21
import SideS36Flag13x0x21
import SideS36Flag14x0x21
import SideS36Flag15x0x21
import ShellPhysicalKLS36Panel
namespace Thomson.PackedShell.S36
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R3.P R3.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R3.P R3.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R6.P R6.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R6.P R6.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R9.P R9.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R9.P R9.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R15.P R15.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R15.P R15.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R22.P R22.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R22.P R22.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R30.P R30.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R30.P R30.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R36.P R36.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R36.P R36.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R39.P R39.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R39.P R39.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R41.P R41.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R41.P R41.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R47.P R47.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R47.P R47.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R50.P R50.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R50.P R50.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R53.P R53.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R53.P R53.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R57.P R57.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R57.P R57.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R60.P R60.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R60.P R60.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R63.P R63.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R63.P R63.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R65.P R65.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R65.P R65.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.S36
