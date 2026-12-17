import SideFoldPieces
import SideS49Bounded
import SideS49Flag0x0x21
import SideS49Flag1x0x21
import SideS49Flag2x0x21
import SideS49Flag3x0x21
import SideS49Flag4x0x21
import SideS49Flag5x0x21
import SideS49Flag6x0x21
import SideS49Flag7x0x21
import SideS49Flag8x0x21
import SideS49Flag9x0x21
import SideS49Flag10x0x21
import SideS49Flag11x0x21
import SideS49Flag12x0x21
import SideS49Flag13x0x21
import SideS49Flag14x0x21
import SideS49Flag15x0x21
import ShellPhysicalKLS49Panel
namespace Thomson.PackedShell.S49
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R0.P R0.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R4.P R4.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R4.P R4.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R7.P R7.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R7.P R7.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R14.P R14.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R14.P R14.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R20.P R20.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R20.P R20.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R0.P R0.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R23.P R23.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R23.P R23.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R0.P R0.M 7) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R26.P R26.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R26.P R26.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R38.P R38.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R38.P R38.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R0.P R0.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R43.P R43.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R43.P R43.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R49.P R49.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R49.P R49.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R51.P R51.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R51.P R51.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R56.P R56.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R56.P R56.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R0.P R0.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.S49
