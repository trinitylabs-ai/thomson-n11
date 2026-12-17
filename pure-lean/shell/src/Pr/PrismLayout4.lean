import PrismColumn
import PrismBook
import PrismLiteral
namespace Thomson.Prism.Route.B4
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def base : Basis := ⟨60,0x18f018e017a018d01790165018c017801640150018b01770163014f013b0126012501110124011000fc0123010f00fb00e70122010e00fa00e600d200bd00bc00a800bb00a7009300ba00a60092007e00b900a50091007d006900540053003f0052003e002a0051003d002900150013001200110010000f,0,0⟩
def g0 : Scatter.Plan := ⟨23,.join 12470 (.join 4732 (.join 2947 (.join 1923 (.join 617 (.one 18) (.join 1136 (.one 17) (.one 38))) (.join 665 (.join 387 (.one 52) (.one 1)) (.join 237 (.one 39) (.one 33)))) (.join 1168 (.join 617 (.join 328 (.one 22) (.one 13)) (.join 73 (.one 21) (.one 44))) (.join 329 (.join 160 (.one 28) (.one 49)) (.join 199 (.one 8) (.one 50))))) (.join 4520 (.join 2636 (.join 2261 (.one 26) (.join 39 (.one 58) (.one 47))) (.join 1096 (.join 12 (.one 31) (.one 4)) (.join 214 (.one 40) (.one 27)))) (.join 551 (.join 461 (.join 43 (.one 34) (.one 25)) (.join 37 (.one 53) (.one 55))) (.join 334 (.join 109 (.one 14) (.one 24)) (.join 473 (.one 2) (.one 9)))))) (.join 7827 (.join 2987 (.join 2313 (.join 537 (.one 51) (.join 1333 (.one 36) (.one 42))) (.join 96 (.join 84 (.one 59) (.one 30)) (.join 12 (.one 15) (.one 41)))) (.join 2369 (.join 1867 (.join 1169 (.one 10) (.one 6)) (.join 216 (.one 45) (.one 56))) (.join 1168 (.join 1057 (.one 16) (.one 37)) (.join 1048 (.one 19) (.one 48))))) (.join 1644 (.join 209 (.join 7 (.one 54) (.join 125 (.one 12) (.one 0))) (.join 267 (.join 261 (.one 32) (.one 43)) (.join 700 (.one 20) (.one 7)))) (.join 821 (.join 701 (.join 44 (.one 23) (.one 11)) (.join 118 (.one 5) (.one 57))) (.join 385 (.join 347 (.one 46) (.one 29)) (.join 279 (.one 3) (.one 35))))))⟩
def g1 : Scatter.Plan := ⟨30,.join 12518 (.join 6485 (.join 1286 (.join 535 (.join 220 (.one 7) (.join 49 (.one 27) (.one 57))) (.join 517 (.join 475 (.one 42) (.one 51)) (.join 8 (.one 47) (.one 56)))) (.join 4445 (.join 2109 (.join 751 (.one 43) (.one 44)) (.join 1585 (.one 5) (.one 40))) (.join 530 (.join 488 (.one 41) (.one 1)) (.join 8 (.one 0) (.one 4))))) (.join 4259 (.join 2305 (.join 204 (.one 11) (.join 212 (.one 55) (.one 23))) (.join 635 (.join 37 (.one 30) (.one 10)) (.join 560 (.one 39) (.one 31)))) (.join 1154 (.join 680 (.join 436 (.one 16) (.one 35)) (.join 285 (.one 21) (.one 22))) (.join 570 (.join 324 (.one 3) (.one 6)) (.join 42 (.one 50) (.one 46)))))) (.join 5800 (.join 3923 (.join 50 (.join 34 (.one 53) (.join 8 (.one 45) (.one 49))) (.join 1593 (.join 541 (.one 59) (.one 54)) (.join 1317 (.one 29) (.one 14)))) (.join 1563 (.join 1195 (.join 751 (.one 33) (.one 34)) (.join 184 (.one 37) (.one 13))) (.join 185 (.join 143 (.one 19) (.one 52)) (.join 8 (.one 48) (.one 58))))) (.join 2897 (.join 651 (.join 69 (.one 2) (.join 297 (.one 38) (.one 26))) (.join 1917 (.join 1193 (.one 28) (.one 12)) (.join 163 (.one 32) (.one 9)))) (.join 1597 (.join 866 (.join 632 (.one 8) (.one 15)) (.join 446 (.one 36) (.one 17))) (.join 395 (.join 386 (.one 18) (.one 20)) (.join 285 (.one 24) (.one 25))))))⟩
def g2 : Scatter.Plan := ⟨746,.join 10756 (.join 6561 (.join 2774 (.join 1615 (.join 746 (.one 0) (.join 634 (.one 45) (.one 28))) (.join 530 (.join 413 (.one 39) (.one 4)) (.join 249 (.one 26) (.one 16)))) (.join 2008 (.join 633 (.join 530 (.one 49) (.one 5)) (.join 1284 (.one 37) (.one 32))) (.join 746 (.join 20 (.one 1) (.one 59)) (.join 195 (.one 46) (.one 43))))) (.join 1670 (.join 774 (.join 9 (.one 23) (.join 460 (.one 27) (.one 6))) (.join 432 (.join 221 (.one 25) (.one 53)) (.join 333 (.one 30) (.one 24)))) (.join 1483 (.join 737 (.join 203 (.one 12) (.one 8)) (.join 290 (.one 3) (.one 35))) (.join 596 (.join 118 (.one 48) (.one 2)) (.join 268 (.one 50) (.one 47)))))) (.join 6176 (.join 1760 (.join 818 (.join 608 (.one 9) (.join 49 (.one 40) (.one 15))) (.join 177 (.join 168 (.one 38) (.one 58)) (.join 409 (.one 22) (.one 11)))) (.join 1924 (.join 1048 (.join 90 (.one 21) (.one 56)) (.join 326 (.one 14) (.one 44))) (.join 920 (.join 56 (.one 33) (.one 52)) (.join 220 (.one 51) (.one 19))))) (.join 3359 (.join 1750 (.join 283 (.one 20) (.join 331 (.one 36) (.one 7))) (.join 864 (.join 849 (.one 57) (.one 41)) (.join 201 (.one 55) (.one 29)))) (.join 981 (.join 479 (.join 119 (.one 31) (.one 54)) (.join 343 (.one 18) (.one 42))) (.join 1335 (.join 263 (.one 10) (.one 17)) (.join 69 (.one 34) (.one 13))))))⟩
def g (i : I) := if i.val = 0 then g0 else if i.val = 1 then g1 else g2
def x0 : Nat := prismNat% 40000
def x1 : Nat := prismNat% 40001
def x2 : Nat := prismNat% 40002
def x3 : Nat := prismNat% 40003
def x4 : Nat := prismNat% 40004
def x5 : Nat := prismNat% 40005
def x6 : Nat := prismNat% 40006
def x7 : Nat := prismNat% 40007
def x8 : Nat := prismNat% 40008
def x9 : Nat := prismNat% 40009
def x10 : Nat := prismNat% 40010
def x11 : Nat := prismNat% 40011
def x12 : Nat := prismNat% 40012
def x13 : Nat := prismNat% 40013
def x14 : Nat := prismNat% 40014
def x15 : Nat := prismNat% 40015
def x16 : Nat := prismNat% 40016
def x17 : Nat := prismNat% 40017
def x18 : Nat := prismNat% 40018
def x19 : Nat := prismNat% 40019
def x20 : Nat := prismNat% 40020
def x21 : Nat := prismNat% 40021
def x22 : Nat := prismNat% 40022
def x23 : Nat := prismNat% 40023
def x24 : Nat := prismNat% 40024
def x25 : Nat := prismNat% 40025
def x26 : Nat := prismNat% 40026
def x27 : Nat := prismNat% 40027
def x28 : Nat := prismNat% 40028
def x29 : Nat := prismNat% 40029
def x30 : Nat := prismNat% 40030
def x31 : Nat := prismNat% 40031
def x32 : Nat := prismNat% 40032
def x33 : Nat := prismNat% 40033
def x34 : Nat := prismNat% 40034
def x35 : Nat := prismNat% 40035
def x36 : Nat := prismNat% 40036
def x37 : Nat := prismNat% 40037
def x38 : Nat := prismNat% 40038
def x39 : Nat := prismNat% 40039
def x40 : Nat := prismNat% 40040
def x41 : Nat := prismNat% 40041
def x42 : Nat := prismNat% 40042
def x43 : Nat := prismNat% 40043
def x44 : Nat := prismNat% 40044
def x45 : Nat := prismNat% 40045
def x46 : Nat := prismNat% 40046
def x47 : Nat := prismNat% 40047
def x48 : Nat := prismNat% 40048
def x49 : Nat := prismNat% 40049
def x50 : Nat := prismNat% 40050
def x51 : Nat := prismNat% 40051
def x52 : Nat := prismNat% 40052
def x53 : Nat := prismNat% 40053
def x54 : Nat := prismNat% 40054
def x55 : Nat := prismNat% 40055
def x56 : Nat := prismNat% 40056
def x57 : Nat := prismNat% 40057
def x58 : Nat := prismNat% 40058
def x59 : Nat := prismNat% 40059
end
end Thomson.Prism.Route.B4
