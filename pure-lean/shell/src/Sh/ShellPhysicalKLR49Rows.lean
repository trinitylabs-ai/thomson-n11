import SideFoldPieces
import SideR49Bounded
import SideR49Flag0x0x21
import SideR49Flag1x0x21
import SideR49Flag2x0x21
import SideR49Flag3x0x21
import SideR49Flag4x0x21
import SideR49Flag5x0x21
import SideR49Flag6x0x21
import SideR49Flag7x0x21
import SideR49Flag8x0x21
import SideR49Flag9x0x21
import SideR49Flag10x0x21
import SideR49Flag11x0x21
import SideR49Flag12x0x21
import SideR49Flag13x0x21
import SideR49Flag14x0x21
import SideR49Flag15x0x21
import ShellPhysicalKLR49Panel
namespace Thomson.PackedShell.R49
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R0.P R0.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R4.P R4.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R4.P R4.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R6.P R6.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R6.P R6.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R13.P R13.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R13.P R13.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R19.P R19.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R19.P R19.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R0.P R0.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R22.P R22.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R22.P R22.M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R0.P R0.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R25.P R25.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R25.P R25.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R37.P R37.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R37.P R37.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R0.P R0.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R42.P R42.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R42.P R42.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R48.P R48.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R48.P R48.M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R0.P R0.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R53.P R53.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R53.P R53.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R0.P R0.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.R49
