import SideFoldPieces
import SideJ15Bounded
import SideJ15Flag0x0x21
import SideJ15Flag1x0x21
import SideJ15Flag2x0x21
import SideJ15Flag3x0x21
import SideJ15Flag4x0x21
import SideJ15Flag5x0x21
import SideJ15Flag6x0x21
import SideJ15Flag7x0x21
import SideJ15Flag8x0x21
import SideJ15Flag9x0x21
import SideJ15Flag10x0x21
import SideJ15Flag11x0x21
import SideJ15Flag12x0x21
import SideJ15Flag13x0x21
import SideJ15Flag14x0x21
import SideJ15Flag15x0x21
import ShellPhysicalKLJ15Panel
namespace Thomson.PackedShell.J15
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed P M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 1) i)) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 2) i guard) 21 chunk2_0_21
#time theorem row3 : enclosed (signed P M 3) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed P M 4) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 4) i)) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 5) i guard) 21 chunk5_0_21
#time theorem row6 : enclosed (signed P M 6) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 6) i)) 21 chunk6_0_21
#time theorem row7 : enclosed (signed P M 7) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 7) i)) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 8) i guard) 21 chunk8_0_21
#time theorem row9 : enclosed (signed P M 9) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed P M 11) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed P M 12) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 12) i)) 21 chunk12_0_21
#time theorem row13 : enclosed (signed P M 13) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 13) i)) 21 chunk13_0_21
#time theorem row14 : enclosed (signed P M 14) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed P M 14) i)) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.J15
