import SideFoldPieces
import SideR35Bounded
import SideR35Flag0x0x21
import SideR35Flag1x0x21
import SideR35Flag2x0x21
import SideR35Flag3x0x21
import SideR35Flag4x0x21
import SideR35Flag5x0x21
import SideR35Flag6x0x21
import SideR35Flag7x0x21
import SideR35Flag8x0x21
import SideR35Flag9x0x21
import SideR35Flag10x0x21
import SideR35Flag11x0x21
import SideR35Flag12x0x21
import SideR35Flag13x0x21
import SideR35Flag14x0x21
import SideR35Flag15x0x21
import ShellPhysicalKLR35Panel
namespace Thomson.PackedShell.R35
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R1.P R1.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R1.P R1.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R4.P R4.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R4.P R4.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R8.P R8.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R8.P R8.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R13.P R13.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R13.P R13.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R15.P R15.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R15.P R15.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R19.P R19.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R19.P R19.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R23.P R23.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R23.P R23.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R25.P R25.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R25.P R25.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R28.P R28.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R28.P R28.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R32.P R32.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R32.P R32.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R35.P R35.M 10) (Glass.unpackNet panel10) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel10)) i) (lane (signed R35.P R35.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R37.P R37.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R37.P R37.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R43.P R43.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R43.P R43.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R46.P R46.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R46.P R46.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R48.P R48.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R48.P R48.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R51.P R51.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R51.P R51.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.R35
