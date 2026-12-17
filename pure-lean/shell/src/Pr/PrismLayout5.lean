import PrismColumn
import PrismBook
import PrismLiteral
namespace Thomson.Prism.Route.B5
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def base : Basis := ⟨50,0x1850171015d0149013501840170015c014801340183016f015b014701330182016e015a014601320181016d015901450131011c010800f400e000cc011b010700f300df00cb011a010600f200de00ca0119010500f100dd00c900090008000700060005,1,0⟩
def g0 : Scatter.Plan := ⟨215,.join 12423 (.join 6784 (.join 3134 (.join 768 (.join 101 (.one 19) (.join 276 (.one 23) (.one 39))) (.join 401 (.one 10) (.join 1348 (.one 9) (.one 42)))) (.join 2481 (.join 997 (.one 37) (.join 513 (.one 25) (.one 21))) (.join 792 (.one 15) (.join 121 (.one 12) (.one 24))))) (.join 3012 (.join 452 (.join 65 (.one 5) (.join 229 (.one 28) (.one 30))) (.join 1010 (.one 0) (.join 1323 (.one 45) (.one 26)))) (.join 1458 (.join 387 (.one 33) (.join 781 (.one 1) (.one 48))) (.join 889 (.join 97 (.one 17) (.one 4)) (.join 140 (.one 20) (.one 13)))))) (.join 4973 (.join 3104 (.join 1003 (.join 93 (.one 7) (.join 293 (.one 31) (.one 40))) (.join 258 (.one 35) (.join 955 (.one 46) (.one 29)))) (.join 1004 (.join 387 (.one 43) (.join 230 (.one 3) (.one 38))) (.join 295 (.one 2) (.join 304 (.one 11) (.one 18))))) (.join 1358 (.join 851 (.join 190 (.one 27) (.join 196 (.one 34) (.one 22))) (.join 52 (.one 41) (.join 411 (.one 8) (.one 14)))) (.join 2757 (.join 110 (.one 49) (.join 1479 (.one 36) (.one 32))) (.join 1331 (.join 162 (.one 47) (.one 16)) (.join 475 (.one 6) (.one 44))))))⟩
def g1 : Scatter.Plan := ⟨125,.join 11489 (.join 5334 (.join 2621 (.join 1483 (.join 578 (.one 3) (.join 863 (.one 22) (.one 46))) (.join 8 (.one 45) (.join 379 (.one 49) (.one 8)))) (.join 1620 (.join 299 (.one 9) (.join 126 (.one 17) (.one 10))) (.join 1043 (.one 11) (.join 42 (.one 26) (.one 25))))) (.join 957 (.join 680 (.join 630 (.one 29) (.join 42 (.one 36) (.one 35))) (.join 235 (.one 39) (.join 31 (.one 41) (.one 32)))) (.join 829 (.join 8 (.one 40) (.join 16 (.one 44) (.one 7))) (.join 3843 (.join 3577 (.one 48) (.one 13)) (.join 485 (.one 28) (.one 14)))))) (.join 6291 (.join 2892 (.join 550 (.join 154 (.one 1) (.join 285 (.one 38) (.one 43))) (.join 1195 (.one 20) (.join 306 (.one 21) (.one 47)))) (.join 3002 (.join 761 (.one 15) (.join 434 (.one 12) (.one 16))) (.join 355 (.one 27) (.join 38 (.one 31) (.one 5))))) (.join 1910 (.join 568 (.join 8 (.one 30) (.join 275 (.one 34) (.one 37))) (.join 401 (.one 42) (.join 222 (.one 4) (.one 6)))) (.join 2902 (.join 751 (.one 23) (.join 1591 (.one 24) (.one 18))) (.join 680 (.join 191 (.one 0) (.one 19)) (.join 145 (.one 2) (.one 33))))))⟩
def g2 : Scatter.Plan := ⟨28,.join 11585 (.join 6278 (.join 4376 (.join 3630 (.join 1148 (.one 19) (.join 66 (.one 8) (.one 49))) (.join 338 (.one 3) (.join 19 (.one 46) (.one 28)))) (.join 498 (.join 19 (.one 40) (.join 456 (.one 2) (.one 27))) (.join 267 (.one 13) (.join 500 (.one 35) (.one 17))))) (.join 2533 (.join 891 (.join 126 (.one 23) (.join 595 (.one 44) (.one 6))) (.join 985 (.one 39) (.join 563 (.one 48) (.one 15)))) (.join 504 (.join 207 (.one 1) (.join 140 (.one 47) (.one 41))) (.join 608 (.join 242 (.one 9) (.one 30)) (.join 802 (.one 36) (.one 11)))))) (.join 6447 (.join 2754 (.join 1759 (.join 544 (.one 34) (.join 912 (.one 21) (.one 14))) (.join 765 (.one 43) (.join 99 (.one 38) (.one 42)))) (.join 634 (.join 106 (.one 31) (.join 511 (.one 24) (.one 7))) (.join 417 (.one 37) (.join 2440 (.one 18) (.one 0))))) (.join 2572 (.join 650 (.join 493 (.one 5) (.join 51 (.one 33) (.one 25))) (.join 707 (.one 12) (.join 697 (.one 32) (.one 22)))) (.join 1393 (.join 637 (.one 29) (.join 517 (.one 16) (.one 10))) (.join 1165 (.join 746 (.one 4) (.one 45)) (.join 196 (.one 20) (.one 26))))))⟩
def g (i : I) := if i.val = 0 then g0 else if i.val = 1 then g1 else g2
def x0 : Nat := prismNat% 50000
def x1 : Nat := prismNat% 50001
def x2 : Nat := prismNat% 50002
def x3 : Nat := prismNat% 50003
def x4 : Nat := prismNat% 50004
def x5 : Nat := prismNat% 50005
def x6 : Nat := prismNat% 50006
def x7 : Nat := prismNat% 50007
def x8 : Nat := prismNat% 50008
def x9 : Nat := prismNat% 50009
def x10 : Nat := prismNat% 50010
def x11 : Nat := prismNat% 50011
def x12 : Nat := prismNat% 50012
def x13 : Nat := prismNat% 50013
def x14 : Nat := prismNat% 50014
def x15 : Nat := prismNat% 50015
def x16 : Nat := prismNat% 50016
def x17 : Nat := prismNat% 50017
def x18 : Nat := prismNat% 50018
def x19 : Nat := prismNat% 50019
def x20 : Nat := prismNat% 50020
def x21 : Nat := prismNat% 50021
def x22 : Nat := prismNat% 50022
def x23 : Nat := prismNat% 50023
def x24 : Nat := prismNat% 50024
def x25 : Nat := prismNat% 50025
def x26 : Nat := prismNat% 50026
def x27 : Nat := prismNat% 50027
def x28 : Nat := prismNat% 50028
def x29 : Nat := prismNat% 50029
def x30 : Nat := prismNat% 50030
def x31 : Nat := prismNat% 50031
def x32 : Nat := prismNat% 50032
def x33 : Nat := prismNat% 50033
def x34 : Nat := prismNat% 50034
def x35 : Nat := prismNat% 50035
def x36 : Nat := prismNat% 50036
def x37 : Nat := prismNat% 50037
def x38 : Nat := prismNat% 50038
def x39 : Nat := prismNat% 50039
def x40 : Nat := prismNat% 50040
def x41 : Nat := prismNat% 50041
def x42 : Nat := prismNat% 50042
def x43 : Nat := prismNat% 50043
def x44 : Nat := prismNat% 50044
def x45 : Nat := prismNat% 50045
def x46 : Nat := prismNat% 50046
def x47 : Nat := prismNat% 50047
def x48 : Nat := prismNat% 50048
def x49 : Nat := prismNat% 50049
end
end Thomson.Prism.Route.B5
