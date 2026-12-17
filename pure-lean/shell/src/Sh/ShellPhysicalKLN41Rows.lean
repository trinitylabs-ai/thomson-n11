import SideFoldPieces
import SideN41Bounded
import SideN41Flag0x0x21
import SideN41Flag1x0x21
import SideN41Flag2x0x21
import SideN41Flag3x0x21
import SideN41Flag4x0x21
import SideN41Flag5x0x21
import SideN41Flag6x0x21
import SideN41Flag7x0x21
import SideN41Flag8x0x21
import SideN41Flag9x0x21
import SideN41Flag10x0x21
import SideN41Flag11x0x21
import SideN41Flag12x0x21
import SideN41Flag13x0x21
import SideN41Flag14x0x21
import SideN41Flag15x0x21
import ShellPhysicalKLN41Panel
namespace Thomson.PackedShell.N41
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed R1.P R1.M 0) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R1.P R1.M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R7.P R7.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R7.P R7.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R11.P R11.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R11.P R11.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R13.P R13.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R13.P R13.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R15.P R15.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R15.P R15.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R17.P R17.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R17.P R17.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R20.P R20.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R20.P R20.M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed R22.P R22.M 7) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R22.P R22.M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R24.P R24.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R24.P R24.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R26.P R26.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R26.P R26.M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed R30.P R30.M 10) (Glass.unpackNet panel7) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel7)) i) (lane (signed R30.P R30.M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R32.P R32.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R32.P R32.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R34.P R34.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R34.P R34.M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed R36.P R36.M 13) (Glass.unpackNet panel13) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel13)) i) (lane (signed R36.P R36.M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R40.P R40.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R40.P R40.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R42.P R42.M 15) (Glass.unpackNet panel15) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel15)) i) (lane (signed R42.P R42.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.N41
