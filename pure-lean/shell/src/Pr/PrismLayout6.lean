import PrismColumn
import PrismBook
import PrismLiteral
namespace Thomson.Prism.Route.B6
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def base : Basis := ⟨50,0x18a01760162014e013a018901750161014d0139018801740160014c013801870173015f014b013701860172015e014a013600b800a40090007c006800b700a3008f007b006700b600a2008e007a006600b500a1008d00790065000e000d000c000b000a,0,1⟩
def g0 : Scatter.Plan := ⟨989,.join 11001 (.join 6069 (.join 3174 (.join 1290 (.join 454 (.one 10) (.join 387 (.one 48) (.one 4))) (.join 527 (.one 31) (.join 1130 (.one 44) (.one 11)))) (.join 1400 (.join 177 (.one 46) (.join 764 (.one 25) (.one 14))) (.join 273 (.one 42) (.join 1169 (.one 15) (.one 5))))) (.join 2720 (.join 1725 (.join 291 (.one 28) (.join 96 (.one 34) (.one 0))) (.join 450 (.one 16) (.join 434 (.one 49) (.one 13)))) (.join 201 (.join 173 (.one 26) (.join 1 (.one 19) (.one 6))) (.join 305 (.join 127 (.one 35) (.one 32)) (.join 836 (.one 12) (.one 9)))))) (.join 4489 (.join 3141 (.join 1094 (.join 374 (.one 47) (.join 333 (.one 20) (.one 38))) (.join 1430 (.one 2) (.join 334 (.one 18) (.one 29)))) (.join 552 (.join 180 (.one 17) (.join 106 (.one 21) (.one 36))) (.join 172 (.one 8) (.join 445 (.one 40) (.one 7))))) (.join 4563 (.join 2481 (.join 1126 (.one 24) (.join 968 (.one 27) (.one 43))) (.join 1438 (.one 3) (.join 89 (.one 30) (.one 39)))) (.join 1240 (.join 251 (.one 23) (.join 366 (.one 41) (.one 22))) (.join 962 (.join 834 (.one 45) (.one 33)) (.join 259 (.one 37) (.one 1))))))⟩
def g1 : Scatter.Plan := ⟨396,.join 11508 (.join 7207 (.join 4481 (.join 1152 (.join 36 (.one 32) (.join 751 (.one 43) (.one 48))) (.join 1523 (.one 6) (.join 1339 (.one 24) (.one 0)))) (.join 1975 (.join 536 (.one 38) (.join 192 (.one 19) (.one 1))) (.join 62 (.one 42) (.join 680 (.one 20) (.one 22))))) (.join 2772 (.join 1653 (.join 276 (.one 47) (.join 929 (.one 23) (.one 9))) (.join 680 (.one 15) (.join 285 (.one 17) (.one 18)))) (.join 334 (.join 284 (.one 11) (.join 42 (.one 26) (.one 25))) (.join 1145 (.join 588 (.one 29) (.one 37)) (.join 42 (.one 31) (.one 30)))))) (.join 6456 (.join 4434 (.join 908 (.join 157 (.one 34) (.join 590 (.one 3) (.one 5))) (.join 519 (.one 4) (.join 285 (.one 7) (.one 8)))) (.join 1297 (.join 168 (.one 28) (.join 1027 (.one 2) (.one 33))) (.join 675 (.one 14) (.join 42 (.one 41) (.one 40))))) (.join 3350 (.join 751 (.join 701 (.one 44) (.join 42 (.one 46) (.one 45))) (.join 257 (.one 49) (.join 2110 (.one 21) (.one 10)))) (.join 1045 (.join 448 (.one 16) (.join 285 (.one 12) (.one 13))) (.join 42 (.join 3 (.one 36) (.one 27)) (.join 8 (.one 35) (.one 39))))))⟩
def g2 : Scatter.Plan := ⟨52,.join 10812 (.join 5696 (.join 3004 (.join 1497 (.join 441 (.one 10) (.join 963 (.one 9) (.one 20))) (.join 376 (.one 16) (.join 267 (.one 44) (.one 28)))) (.join 1946 (.join 1163 (.one 27) (.join 460 (.one 14) (.one 41))) (.join 621 (.one 1) (.join 60 (.one 24) (.one 8))))) (.join 3661 (.join 2028 (.join 700 (.one 30) (.join 870 (.one 7) (.one 4))) (.join 288 (.one 34) (.join 801 (.one 45) (.one 43)))) (.join 765 (.join 320 (.one 13) (.join 363 (.one 42) (.one 49))) (.join 394 (.join 356 (.one 12) (.one 31)) (.join 245 (.one 15) (.one 23)))))) (.join 5917 (.join 3852 (.join 2095 (.join 714 (.one 6) (.join 1268 (.one 22) (.one 46))) (.join 746 (.one 2) (.join 885 (.one 35) (.one 11)))) (.join 1017 (.join 19 (.one 33) (.join 845 (.one 19) (.one 32))) (.join 261 (.one 39) (.join 41 (.one 21) (.one 0))))) (.join 3144 (.join 1706 (.join 251 (.one 25) (.join 864 (.one 48) (.one 47))) (.join 322 (.one 36) (.join 1074 (.one 29) (.one 5)))) (.join 2748 (.join 765 (.one 18) (.join 873 (.one 17) (.one 26))) (.join 781 (.join 35 (.one 38) (.one 3)) (.join 83 (.one 40) (.one 37))))))⟩
def g (i : I) := if i.val = 0 then g0 else if i.val = 1 then g1 else g2
def x0 : Nat := prismNat% 60000
def x1 : Nat := prismNat% 60001
def x2 : Nat := prismNat% 60002
def x3 : Nat := prismNat% 60003
def x4 : Nat := prismNat% 60004
def x5 : Nat := prismNat% 60005
def x6 : Nat := prismNat% 60006
def x7 : Nat := prismNat% 60007
def x8 : Nat := prismNat% 60008
def x9 : Nat := prismNat% 60009
def x10 : Nat := prismNat% 60010
def x11 : Nat := prismNat% 60011
def x12 : Nat := prismNat% 60012
def x13 : Nat := prismNat% 60013
def x14 : Nat := prismNat% 60014
def x15 : Nat := prismNat% 60015
def x16 : Nat := prismNat% 60016
def x17 : Nat := prismNat% 60017
def x18 : Nat := prismNat% 60018
def x19 : Nat := prismNat% 60019
def x20 : Nat := prismNat% 60020
def x21 : Nat := prismNat% 60021
def x22 : Nat := prismNat% 60022
def x23 : Nat := prismNat% 60023
def x24 : Nat := prismNat% 60024
def x25 : Nat := prismNat% 60025
def x26 : Nat := prismNat% 60026
def x27 : Nat := prismNat% 60027
def x28 : Nat := prismNat% 60028
def x29 : Nat := prismNat% 60029
def x30 : Nat := prismNat% 60030
def x31 : Nat := prismNat% 60031
def x32 : Nat := prismNat% 60032
def x33 : Nat := prismNat% 60033
def x34 : Nat := prismNat% 60034
def x35 : Nat := prismNat% 60035
def x36 : Nat := prismNat% 60036
def x37 : Nat := prismNat% 60037
def x38 : Nat := prismNat% 60038
def x39 : Nat := prismNat% 60039
def x40 : Nat := prismNat% 60040
def x41 : Nat := prismNat% 60041
def x42 : Nat := prismNat% 60042
def x43 : Nat := prismNat% 60043
def x44 : Nat := prismNat% 60044
def x45 : Nat := prismNat% 60045
def x46 : Nat := prismNat% 60046
def x47 : Nat := prismNat% 60047
def x48 : Nat := prismNat% 60048
def x49 : Nat := prismNat% 60049
end
end Thomson.Prism.Route.B6
