import SideFoldPieces
import SideM43Bounded
import SideM43Flag0x0x21
import SideM43Flag1x0x21
import SideM43Flag2x0x21
import SideM43Flag3x0x21
import SideM43Flag4x0x21
import SideM43Flag5x0x21
import SideM43Flag6x0x21
import SideM43Flag7x0x21
import SideM43Flag8x0x21
import SideM43Flag9x0x21
import SideM43Flag10x0x21
import SideM43Flag11x0x21
import SideM43Flag12x0x21
import SideM43Flag13x0x21
import SideM43Flag14x0x21
import SideM43Flag15x0x21
import ShellPhysicalKLM43Panel
namespace Thomson.PackedShell.M43
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R2.P R2.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R2.P R2.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : enclosed (signed R2.P R2.M 1) (Glass.unpackNet panel1) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel1)) i) (lane (signed R2.P R2.M 1) i)) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed R2.P R2.M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed R2.P R2.M 2) i guard) 21 chunk2_0_21
#time theorem row3 : enclosed (signed R6.P R6.M 3) (Glass.unpackNet panel3) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel3)) i) (lane (signed R6.P R6.M 3) i)) 21 chunk3_0_21
#time theorem row4 : enclosed (signed R8.P R8.M 4) (Glass.unpackNet panel4) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel4)) i) (lane (signed R8.P R8.M 4) i)) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed R9.P R9.M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed R9.P R9.M 5) i guard) 21 chunk5_0_21
#time theorem row6 : enclosed (signed R13.P R13.M 6) (Glass.unpackNet panel6) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel6)) i) (lane (signed R13.P R13.M 6) i)) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R9.P R9.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R9.P R9.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed R8.P R8.M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed R8.P R8.M 8) i guard) 21 chunk8_0_21
#time theorem row9 : enclosed (signed R15.P R15.M 9) (Glass.unpackNet panel9) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel9)) i) (lane (signed R15.P R15.M 9) i)) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R2.P R2.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R2.P R2.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : enclosed (signed R18.P R18.M 11) (Glass.unpackNet panel11) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel11)) i) (lane (signed R18.P R18.M 11) i)) 21 chunk11_0_21
#time theorem row12 : enclosed (signed R21.P R21.M 12) (Glass.unpackNet panel12) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel12)) i) (lane (signed R21.P R21.M 12) i)) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R9.P R9.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R9.P R9.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : enclosed (signed R24.P R24.M 14) (Glass.unpackNet panel14) = true := SideFold.whole (fun i => inside (((Glass.unpackNet panel14)) i) (lane (signed R24.P R24.M 14) i)) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed R9.P R9.M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed R9.P R9.M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M43
