import SideFoldPieces
import SideJ51Bounded
import SideJ51Flag0x0x21
import SideJ51Flag1x0x21
import SideJ51Flag2x0x21
import SideJ51Flag3x0x21
import SideJ51Flag4x0x21
import SideJ51Flag5x0x21
import SideJ51Flag6x0x21
import SideJ51Flag7x0x21
import SideJ51Flag8x0x21
import SideJ51Flag9x0x21
import SideJ51Flag10x0x21
import SideJ51Flag11x0x21
import SideJ51Flag12x0x21
import SideJ51Flag13x0x21
import SideJ51Flag14x0x21
import SideJ51Flag15x0x21
import ShellPhysicalKLJ51Panel
namespace Thomson.PackedShell.J51
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : enclosed (signed P M 0) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed P M 0) i)) 21 chunk0_0_21
#time theorem row1 : enclosed (signed P M 1) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed P M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed P M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed P M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed P M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed P M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed P M 4) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed P M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed P M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed P M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed P M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed P M 7) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 7) i)) 21 chunk7_0_21
#time theorem row8 : enclosed (signed P M 8) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed P M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed P M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed P M 9) i)) 21 chunk9_0_21
#time theorem row10 : enclosed (signed P M 10) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed P M 10) i)) 21 chunk10_0_21
#time theorem row11 : enclosed (signed P M 11) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed P M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed P M 12) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed P M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed P M 14) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed P M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed P M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed P M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.J51
