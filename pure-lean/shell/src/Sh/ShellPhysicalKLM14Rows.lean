import SideFoldPieces
import SideM14Bounded
import SideM14Flag0x0x21
import SideM14Flag1x0x21
import SideM14Flag2x0x21
import SideM14Flag3x0x21
import SideM14Flag4x0x21
import SideM14Flag5x0x21
import SideM14Flag6x0x21
import SideM14Flag7x0x21
import SideM14Flag8x0x21
import SideM14Flag9x0x21
import SideM14Flag10x0x21
import SideM14Flag11x0x21
import SideM14Flag12x0x21
import SideM14Flag13x0x21
import SideM14Flag14x0x21
import SideM14Flag15x0x21
import ShellPhysicalKLM14Panel
namespace Thomson.PackedShell.M14
open Plane Profile
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 65000000
#time theorem row0 : foldAnd (fun i => trial (signed R0.P R0.M 0) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 0) i guard) 21 chunk0_0_21
#time theorem row1 : foldAnd (fun i => trial (signed R0.P R0.M 1) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 1) i guard) 21 chunk1_0_21
#time theorem row2 : foldAnd (fun i => trial (signed R0.P R0.M 2) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 2) i guard) 21 chunk2_0_21
#time theorem row3 : foldAnd (fun i => trial (signed R0.P R0.M 3) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 3) i guard) 21 chunk3_0_21
#time theorem row4 : foldAnd (fun i => trial (signed R0.P R0.M 4) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 4) i guard) 21 chunk4_0_21
#time theorem row5 : foldAnd (fun i => trial (signed R0.P R0.M 5) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 5) i guard) 21 chunk5_0_21
#time theorem row6 : foldAnd (fun i => trial (signed R0.P R0.M 6) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 6) i guard) 21 chunk6_0_21
#time theorem row7 : foldAnd (fun i => trial (signed R0.P R0.M 7) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 7) i guard) 21 chunk7_0_21
#time theorem row8 : foldAnd (fun i => trial (signed R0.P R0.M 8) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 8) i guard) 21 chunk8_0_21
#time theorem row9 : foldAnd (fun i => trial (signed R0.P R0.M 9) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 9) i guard) 21 chunk9_0_21
#time theorem row10 : foldAnd (fun i => trial (signed R0.P R0.M 10) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 10) i guard) 21 chunk10_0_21
#time theorem row11 : foldAnd (fun i => trial (signed R0.P R0.M 11) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 11) i guard) 21 chunk11_0_21
#time theorem row12 : foldAnd (fun i => trial (signed R0.P R0.M 12) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 12) i guard) 21 chunk12_0_21
#time theorem row13 : foldAnd (fun i => trial (signed R0.P R0.M 13) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 13) i guard) 21 chunk13_0_21
#time theorem row14 : foldAnd (fun i => trial (signed R0.P R0.M 14) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 14) i guard) 21 chunk14_0_21
#time theorem row15 : foldAnd (fun i => trial (signed R0.P R0.M 15) i guard) 21 = true := SideFold.whole (fun i => trial (signed R0.P R0.M 15) i guard) 21 chunk15_0_21
#print axioms row15
end Thomson.PackedShell.M14
