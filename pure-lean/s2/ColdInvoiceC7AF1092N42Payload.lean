import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1092N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1092 : Nat := laneScratch% 2452270532609
def v1093 : Nat := laneScratch% 2452270532610
def v1094 : Nat := laneScratch% 2452270532611
def v1095 : Nat := laneScratch% 2452270532612
def v1096 : Nat := laneScratch% 2452270532613
def v1097 : Nat := laneScratch% 2452270532614
def v1098 : Nat := laneScratch% 2452270532615
def v1099 : Nat := laneScratch% 2452270532616
def v1100 : Nat := laneScratch% 2452270532617
def v1101 : Nat := laneScratch% 2452270532618
def v1102 : Nat := laneScratch% 2452270532619
def v1103 : Nat := laneScratch% 2452270532620
def v1104 : Nat := laneScratch% 2452270532621
def v1105 : Nat := laneScratch% 2452270532622
def v1106 : Nat := laneScratch% 2452270532623
def v1107 : Nat := laneScratch% 2452270532624
def v1108 : Nat := laneScratch% 2452270532625
def v1109 : Nat := laneScratch% 2452270532626
def v1110 : Nat := laneScratch% 2452270532627
def v1111 : Nat := laneScratch% 2452270532628
def v1112 : Nat := laneScratch% 2452270532629
def v1113 : Nat := laneScratch% 2452270532630
def v1114 : Nat := laneScratch% 2452270532631
def v1115 : Nat := laneScratch% 2452270532632
def v1116 : Nat := laneScratch% 2452270532633
def v1117 : Nat := laneScratch% 2452270532634
def v1118 : Nat := laneScratch% 2452270532635
def v1119 : Nat := laneScratch% 2452270532636
def v1120 : Nat := laneScratch% 2452270532637
def v1121 : Nat := laneScratch% 2452270532638
def v1122 : Nat := laneScratch% 2452270532639
def v1123 : Nat := laneScratch% 2452270532640
def v1124 : Nat := laneScratch% 2452270532641
def v1125 : Nat := laneScratch% 2452270532642
def v1126 : Nat := laneScratch% 2452270532643
def v1127 : Nat := laneScratch% 2452270532644
def v1128 : Nat := laneScratch% 2452270532645
def v1129 : Nat := laneScratch% 2452270532646
def v1130 : Nat := laneScratch% 2452270532647
def v1131 : Nat := laneScratch% 2452270532648
def v1132 : Nat := laneScratch% 2452270532649
def v1133 : Nat := laneScratch% 2452270532650
def r : Triple := ⟨(Int.ofNat (laneScratch% 2452270532651)),(Int.ofNat (laneScratch% 2452270532652)),(Int.ofNat (laneScratch% 2452270532653))⟩
def cols : List Nat := [v1092,v1093,v1094,v1095,v1096,v1097,v1098,v1099,v1100,v1101,v1102,v1103,v1104,v1105,v1106,v1107,v1108,v1109,v1110,v1111,v1112,v1113,v1114,v1115,v1116,v1117,v1118,v1119,v1120,v1121,v1122,v1123,v1124,v1125,v1126,v1127,v1128,v1129,v1130,v1131,v1132,v1133]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1092N42
