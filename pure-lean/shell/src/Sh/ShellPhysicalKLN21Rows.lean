import SideFoldPieces
import SideN21Bounded
import SideN21Flag0x0x21
import SideN21Flag1x0x21
import SideN21Flag2x0x21
import SideN21Flag3x0x21
import SideN21Flag4x0x21
import SideN21Flag5x0x21
import SideN21Flag6x0x21
import SideN21Flag7x0x21
import SideN21Flag8x0x21
import SideN21Flag9x0x21
import SideN21Flag10x0x21
import SideN21Flag11x0x21
import SideN21Flag12x0x21
import SideN21Flag13x0x21
import SideN21Flag14x0x21
import SideN21Flag15x0x21
import ShellPhysicalKLN21Panel
namespace Thomson.PackedShell.N21
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R2.P R2.M 0) (Glass.unpackNet panel0) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel0)) i) (lane (signed R2.P R2.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R10.P R10.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R10.P R10.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R12.P R12.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R12.P R12.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R14.P R14.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R14.P R14.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R2.P R2.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R2.P R2.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R21.P R21.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R21.P R21.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R23.P R23.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R23.P R23.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R25.P R25.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R25.P R25.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R27.P R27.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R27.P R27.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R29.P R29.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R29.P R29.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R27.P R27.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R27.P R27.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R31.P R31.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R31.P R31.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R33.P R33.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R33.P R33.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R35.P R35.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R35.P R35.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R38.P R38.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R38.P R38.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R45.P R45.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R45.P R45.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.N21
