import PrismColumn
import PrismBook
import PrismLiteral
namespace Thomson.Prism.Route.B7
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def base : Basis := ⟨49,0x121010d00f900e500d10120010c00f800e400d0011f010b00f700e300cf011e010a00f600e200ce011d010900f500e100cd0180016c015801440130017f016b01570143012f017e016a01560142012e017d016901550141012d0004000300020001,1,1⟩
def g0 : Scatter.Plan := ⟨17,.join 11515 (.join 5771 (.join 1870 (.join 924 (.join 617 (.one 39) (.join 84 (.one 34) (.one 15))) (.join 152 (.one 13) (.join 715 (.one 46) (.one 19)))) (.join 2639 (.join 967 (.one 5) (.join 844 (.one 27) (.one 11))) (.join 387 (.one 22) (.join 743 (.one 3) (.one 41))))) (.join 1609 (.join 1169 (.join 13 (.one 18) (.join 472 (.one 32) (.one 36))) (.join 12 (.one 8) (.join 277 (.one 47) (.one 20)))) (.join 2317 (.join 1148 (.one 25) (.join 736 (.one 16) (.one 28))) (.join 630 (.one 6) (.join 1168 (.one 30) (.one 45)))))) (.join 6311 (.join 3364 (.join 784 (.join 617 (.one 42) (.join 79 (.one 37) (.one 33))) (.join 1080 (.one 23) (.join 594 (.one 48) (.one 9)))) (.join 1796 (.join 177 (.one 24) (.join 1002 (.one 21) (.one 40))) (.join 16 (.one 35) (.join 387 (.one 12) (.one 1))))) (.join 2163 (.join 994 (.join 116 (.one 29) (.join 617 (.one 43) (.one 38))) (.join 174 (.one 14) (.join 417 (.one 44) (.one 10)))) (.join 1936 (.join 529 (.one 4) (.join 1020 (.one 26) (.one 17))) (.join 1169 (.join 782 (.one 2) (.one 7)) (.join 371 (.one 0) (.one 31))))))⟩
def g1 : Scatter.Plan := ⟨118,.join 11783 (.join 4934 (.join 4132 (.join 1744 (.join 751 (.one 32) (.join 53 (.one 33) (.one 45))) (.join 683 (.one 7) (.join 1025 (.one 21) (.one 24)))) (.join 515 (.join 285 (.one 34) (.join 28 (.one 39) (.one 31))) (.join 122 (.one 25) (.join 123 (.one 16) (.one 10))))) (.join 3077 (.join 678 (.join 8 (.one 9) (.join 385 (.one 13) (.one 35))) (.join 1648 (.one 40) (.join 376 (.one 47) (.one 3)))) (.join 2560 (.join 153 (.one 48) (.join 1814 (.one 6) (.one 2))) (.join 532 (.one 12) (.join 602 (.one 27) (.one 46)))))) (.join 4445 (.join 2102 (.join 751 (.join 71 (.one 37) (.join 214 (.one 28) (.one 42))) (.join 285 (.one 38) (.join 554 (.one 43) (.one 0)))) (.join 1663 (.join 42 (.one 20) (.join 8 (.one 19) (.one 23))) (.join 358 (.one 26) (.join 321 (.one 29) (.one 15))))) (.join 3336 (.join 285 (.join 41 (.one 36) (.join 8 (.one 14) (.one 18))) (.join 478 (.one 41) (.join 110 (.one 11) (.one 30)))) (.join 108 (.join 58 (.one 22) (.join 42 (.one 5) (.one 4))) (.join 2528 (.join 2234 (.one 8) (.one 17)) (.join 966 (.one 1) (.one 44))))))⟩
def g2 : Scatter.Plan := ⟨1317,.join 9962 (.join 5180 (.join 1971 (.join 1107 (.join 302 (.one 29) (.join 406 (.one 28) (.one 0))) (.join 347 (.one 17) (.join 38 (.one 4) (.one 42)))) (.join 1511 (.join 182 (.one 16) (.join 104 (.one 45) (.one 37))) (.join 952 (.one 8) (.join 35 (.one 1) (.one 48))))) (.join 2028 (.join 1056 (.join 658 (.one 9) (.join 105 (.one 3) (.one 26))) (.join 348 (.one 5) (.join 89 (.one 19) (.one 32)))) (.join 1404 (.join 135 (.one 13) (.join 765 (.one 40) (.one 35))) (.join 407 (.one 23) (.join 640 (.one 24) (.one 43)))))) (.join 5338 (.join 2562 (.join 462 (.join 148 (.one 10) (.join 312 (.one 46) (.one 7))) (.join 862 (.one 38) (.join 80 (.one 6) (.one 20)))) (.join 2316 (.join 662 (.one 30) (.join 962 (.one 44) (.one 12))) (.join 110 (.one 33) (.join 62 (.one 2) (.one 11))))) (.join 2424 (.join 396 (.join 252 (.one 41) (.join 140 (.one 22) (.one 27))) (.join 369 (.one 14) (.join 351 (.one 36) (.one 21)))) (.join 2135 (.join 652 (.one 18) (.join 765 (.one 39) (.one 34))) (.join 622 (.join 619 (.one 47) (.one 15)) (.join 1062 (.one 31) (.one 25))))))⟩
def g (i : I) := if i.val = 0 then g0 else if i.val = 1 then g1 else g2
def x0 : Nat := prismNat% 70000
def x1 : Nat := prismNat% 70001
def x2 : Nat := prismNat% 70002
def x3 : Nat := prismNat% 70003
def x4 : Nat := prismNat% 70004
def x5 : Nat := prismNat% 70005
def x6 : Nat := prismNat% 70006
def x7 : Nat := prismNat% 70007
def x8 : Nat := prismNat% 70008
def x9 : Nat := prismNat% 70009
def x10 : Nat := prismNat% 70010
def x11 : Nat := prismNat% 70011
def x12 : Nat := prismNat% 70012
def x13 : Nat := prismNat% 70013
def x14 : Nat := prismNat% 70014
def x15 : Nat := prismNat% 70015
def x16 : Nat := prismNat% 70016
def x17 : Nat := prismNat% 70017
def x18 : Nat := prismNat% 70018
def x19 : Nat := prismNat% 70019
def x20 : Nat := prismNat% 70020
def x21 : Nat := prismNat% 70021
def x22 : Nat := prismNat% 70022
def x23 : Nat := prismNat% 70023
def x24 : Nat := prismNat% 70024
def x25 : Nat := prismNat% 70025
def x26 : Nat := prismNat% 70026
def x27 : Nat := prismNat% 70027
def x28 : Nat := prismNat% 70028
def x29 : Nat := prismNat% 70029
def x30 : Nat := prismNat% 70030
def x31 : Nat := prismNat% 70031
def x32 : Nat := prismNat% 70032
def x33 : Nat := prismNat% 70033
def x34 : Nat := prismNat% 70034
def x35 : Nat := prismNat% 70035
def x36 : Nat := prismNat% 70036
def x37 : Nat := prismNat% 70037
def x38 : Nat := prismNat% 70038
def x39 : Nat := prismNat% 70039
def x40 : Nat := prismNat% 70040
def x41 : Nat := prismNat% 70041
def x42 : Nat := prismNat% 70042
def x43 : Nat := prismNat% 70043
def x44 : Nat := prismNat% 70044
def x45 : Nat := prismNat% 70045
def x46 : Nat := prismNat% 70046
def x47 : Nat := prismNat% 70047
def x48 : Nat := prismNat% 70048
end
end Thomson.Prism.Route.B7
