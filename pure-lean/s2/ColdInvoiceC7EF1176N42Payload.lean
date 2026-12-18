import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1176N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1176 : Nat := laneScratch% 2521694738433
def v1177 : Nat := laneScratch% 2521694738434
def v1178 : Nat := laneScratch% 2521694738435
def v1179 : Nat := laneScratch% 2521694738436
def v1180 : Nat := laneScratch% 2521694738437
def v1181 : Nat := laneScratch% 2521694738438
def v1182 : Nat := laneScratch% 2521694738439
def v1183 : Nat := laneScratch% 2521694738440
def v1184 : Nat := laneScratch% 2521694738441
def v1185 : Nat := laneScratch% 2521694738442
def v1186 : Nat := laneScratch% 2521694738443
def v1187 : Nat := laneScratch% 2521694738444
def v1188 : Nat := laneScratch% 2521694738445
def v1189 : Nat := laneScratch% 2521694738446
def v1190 : Nat := laneScratch% 2521694738447
def v1191 : Nat := laneScratch% 2521694738448
def v1192 : Nat := laneScratch% 2521694738449
def v1193 : Nat := laneScratch% 2521694738450
def v1194 : Nat := laneScratch% 2521694738451
def v1195 : Nat := laneScratch% 2521694738452
def v1196 : Nat := laneScratch% 2521694738453
def v1197 : Nat := laneScratch% 2521694738454
def v1198 : Nat := laneScratch% 2521694738455
def v1199 : Nat := laneScratch% 2521694738456
def v1200 : Nat := laneScratch% 2521694738457
def v1201 : Nat := laneScratch% 2521694738458
def v1202 : Nat := laneScratch% 2521694738459
def v1203 : Nat := laneScratch% 2521694738460
def v1204 : Nat := laneScratch% 2521694738461
def v1205 : Nat := laneScratch% 2521694738462
def v1206 : Nat := laneScratch% 2521694738463
def v1207 : Nat := laneScratch% 2521694738464
def v1208 : Nat := laneScratch% 2521694738465
def v1209 : Nat := laneScratch% 2521694738466
def v1210 : Nat := laneScratch% 2521694738467
def v1211 : Nat := laneScratch% 2521694738468
def v1212 : Nat := laneScratch% 2521694738469
def v1213 : Nat := laneScratch% 2521694738470
def v1214 : Nat := laneScratch% 2521694738471
def v1215 : Nat := laneScratch% 2521694738472
def v1216 : Nat := laneScratch% 2521694738473
def v1217 : Nat := laneScratch% 2521694738474
def r : Triple := ⟨(Int.ofNat (laneScratch% 2521694738475)),(Int.ofNat (laneScratch% 2521694738476)),(Int.ofNat (laneScratch% 2521694738477))⟩
def cols : List Nat := [v1176,v1177,v1178,v1179,v1180,v1181,v1182,v1183,v1184,v1185,v1186,v1187,v1188,v1189,v1190,v1191,v1192,v1193,v1194,v1195,v1196,v1197,v1198,v1199,v1200,v1201,v1202,v1203,v1204,v1205,v1206,v1207,v1208,v1209,v1210,v1211,v1212,v1213,v1214,v1215,v1216,v1217]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1176N42
