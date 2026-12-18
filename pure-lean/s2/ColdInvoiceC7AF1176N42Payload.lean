import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1176N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1176 : Nat := laneScratch% 2452975261697
def v1177 : Nat := laneScratch% 2452975261698
def v1178 : Nat := laneScratch% 2452975261699
def v1179 : Nat := laneScratch% 2452975261700
def v1180 : Nat := laneScratch% 2452975261701
def v1181 : Nat := laneScratch% 2452975261702
def v1182 : Nat := laneScratch% 2452975261703
def v1183 : Nat := laneScratch% 2452975261704
def v1184 : Nat := laneScratch% 2452975261705
def v1185 : Nat := laneScratch% 2452975261706
def v1186 : Nat := laneScratch% 2452975261707
def v1187 : Nat := laneScratch% 2452975261708
def v1188 : Nat := laneScratch% 2452975261709
def v1189 : Nat := laneScratch% 2452975261710
def v1190 : Nat := laneScratch% 2452975261711
def v1191 : Nat := laneScratch% 2452975261712
def v1192 : Nat := laneScratch% 2452975261713
def v1193 : Nat := laneScratch% 2452975261714
def v1194 : Nat := laneScratch% 2452975261715
def v1195 : Nat := laneScratch% 2452975261716
def v1196 : Nat := laneScratch% 2452975261717
def v1197 : Nat := laneScratch% 2452975261718
def v1198 : Nat := laneScratch% 2452975261719
def v1199 : Nat := laneScratch% 2452975261720
def v1200 : Nat := laneScratch% 2452975261721
def v1201 : Nat := laneScratch% 2452975261722
def v1202 : Nat := laneScratch% 2452975261723
def v1203 : Nat := laneScratch% 2452975261724
def v1204 : Nat := laneScratch% 2452975261725
def v1205 : Nat := laneScratch% 2452975261726
def v1206 : Nat := laneScratch% 2452975261727
def v1207 : Nat := laneScratch% 2452975261728
def v1208 : Nat := laneScratch% 2452975261729
def v1209 : Nat := laneScratch% 2452975261730
def v1210 : Nat := laneScratch% 2452975261731
def v1211 : Nat := laneScratch% 2452975261732
def v1212 : Nat := laneScratch% 2452975261733
def v1213 : Nat := laneScratch% 2452975261734
def v1214 : Nat := laneScratch% 2452975261735
def v1215 : Nat := laneScratch% 2452975261736
def v1216 : Nat := laneScratch% 2452975261737
def v1217 : Nat := laneScratch% 2452975261738
def r : Triple := ⟨(Int.ofNat (laneScratch% 2452975261739)),(Int.ofNat (laneScratch% 2452975261740)),(Int.ofNat (laneScratch% 2452975261741))⟩
def cols : List Nat := [v1176,v1177,v1178,v1179,v1180,v1181,v1182,v1183,v1184,v1185,v1186,v1187,v1188,v1189,v1190,v1191,v1192,v1193,v1194,v1195,v1196,v1197,v1198,v1199,v1200,v1201,v1202,v1203,v1204,v1205,v1206,v1207,v1208,v1209,v1210,v1211,v1212,v1213,v1214,v1215,v1216,v1217]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1176N42
