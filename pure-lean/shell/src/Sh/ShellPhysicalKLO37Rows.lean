import SideFoldPieces
import SideO37Bounded
import SideO37Flag0x0x21
import SideO37Flag1x0x21
import SideO37Flag2x0x21
import SideO37Flag3x0x21
import SideO37Flag4x0x21
import SideO37Flag5x0x21
import SideO37Flag6x0x21
import SideO37Flag7x0x21
import SideO37Flag8x0x21
import SideO37Flag9x0x21
import SideO37Flag10x0x21
import SideO37Flag11x0x21
import SideO37Flag12x0x21
import SideO37Flag13x0x21
import SideO37Flag14x0x21
import SideO37Flag15x0x21
import ShellPhysicalKLO37Panel
namespace Thomson.PackedShell.O37
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R3.P R3.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R3.P R3.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R8.P R8.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R8.P R8.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R13.P R13.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R13.P R13.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R19.P R19.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R19.P R19.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R23.P R23.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R23.P R23.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R31.P R31.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R31.P R31.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R39.P R39.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R39.P R39.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R41.P R41.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R41.P R41.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R46.P R46.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R46.P R46.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R52.P R52.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R52.P R52.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R56.P R56.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R56.P R56.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R60.P R60.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R60.P R60.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R65.P R65.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R65.P R65.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R67.P R67.M 13) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R67.P R67.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R72.P R72.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R72.P R72.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R80.P R80.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R80.P R80.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.O37
