import SideFoldPieces
import SideI26Bounded
import SideI26Flag0x0x21
import SideI26Flag1x0x21
import SideI26Flag2x0x21
import SideI26Flag3x0x21
import SideI26Flag4x0x21
import SideI26Flag5x0x21
import SideI26Flag6x0x21
import SideI26Flag7x0x21
import SideI26Flag8x0x21
import SideI26Flag9x0x21
import SideI26Flag10x0x21
import SideI26Flag11x0x21
import SideI26Flag12x0x21
import SideI26Flag13x0x21
import SideI26Flag14x0x21
import SideI26Flag15x0x21
import ShellPhysicalKLI26Panel
namespace Thomson.PackedShell.I26
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed P M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R0.P R0.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R0.P R0.M 1) i)) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed P M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 2) i guard) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R1.P R1.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R1.P R1.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R2.P R2.M 4) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R2.P R2.M 4) i)) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed P M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 5) i guard) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R3.P R3.M 6) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R3.P R3.M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed P M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed P M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 8) i guard) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R4.P R4.M 9) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R4.P R4.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed P M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R5.P R5.M 11) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R5.P R5.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R6.P R6.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R6.P R6.M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed P M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R7.P R7.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R7.P R7.M 14) i)) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed P M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed P M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.I26
