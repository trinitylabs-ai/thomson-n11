import SideFoldPieces
import SideR12Bounded
import SideR12Flag0x0x21
import SideR12Flag1x0x21
import SideR12Flag2x0x21
import SideR12Flag3x0x21
import SideR12Flag4x0x21
import SideR12Flag5x0x21
import SideR12Flag6x0x21
import SideR12Flag7x0x21
import SideR12Flag8x0x21
import SideR12Flag9x0x21
import SideR12Flag10x0x21
import SideR12Flag11x0x21
import SideR12Flag12x0x21
import SideR12Flag13x0x21
import SideR12Flag14x0x21
import SideR12Flag15x0x21
import ShellPhysicalKLR12Panel
namespace Thomson.PackedShell.R12
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R0.P R0.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R8.P R8.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R8.P R8.M 1) i)) 21 chunk1_0_21
#time theorem row2 : enclosed (signed R11.P R11.M 2) (Glass.unpackNet panel2) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel2)) i) (lane (signed R11.P R11.M 2) i)) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R17.P R17.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R17.P R17.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R23.P R23.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R23.P R23.M 4) i)) 21 chunk4_0_21
#time theorem row5 : enclosed (signed R24.P R24.M 5) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R24.P R24.M 5) i)) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R30.P R30.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R30.P R30.M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R31.P R31.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R31.P R31.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : enclosed (signed R34.P R34.M 8) (Glass.unpackNet panel8) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel8)) i) (lane (signed R34.P R34.M 8) i)) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R40.P R40.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R40.P R40.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R24.P R24.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R24.P R24.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R48.P R48.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R48.P R48.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R54.P R54.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R54.P R54.M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R31.P R31.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R31.P R31.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R59.P R59.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R59.P R59.M 14) i)) 21 chunk14_0_21
#time theorem row15 : enclosed (signed R0.P R0.M 15) (Glass.unpackNet panel5) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel5)) i) (lane (signed R0.P R0.M 15) i)) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.R12
