import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1260N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1260 : Nat := laneScratch% 2522399467521
def v1261 : Nat := laneScratch% 2522399467522
def v1262 : Nat := laneScratch% 2522399467523
def v1263 : Nat := laneScratch% 2522399467524
def v1264 : Nat := laneScratch% 2522399467525
def v1265 : Nat := laneScratch% 2522399467526
def v1266 : Nat := laneScratch% 2522399467527
def v1267 : Nat := laneScratch% 2522399467528
def v1268 : Nat := laneScratch% 2522399467529
def v1269 : Nat := laneScratch% 2522399467530
def v1270 : Nat := laneScratch% 2522399467531
def v1271 : Nat := laneScratch% 2522399467532
def v1272 : Nat := laneScratch% 2522399467533
def v1273 : Nat := laneScratch% 2522399467534
def v1274 : Nat := laneScratch% 2522399467535
def v1275 : Nat := laneScratch% 2522399467536
def v1276 : Nat := laneScratch% 2522399467537
def v1277 : Nat := laneScratch% 2522399467538
def v1278 : Nat := laneScratch% 2522399467539
def v1279 : Nat := laneScratch% 2522399467540
def v1280 : Nat := laneScratch% 2522399467541
def v1281 : Nat := laneScratch% 2522399467542
def v1282 : Nat := laneScratch% 2522399467543
def v1283 : Nat := laneScratch% 2522399467544
def v1284 : Nat := laneScratch% 2522399467545
def v1285 : Nat := laneScratch% 2522399467546
def v1286 : Nat := laneScratch% 2522399467547
def v1287 : Nat := laneScratch% 2522399467548
def v1288 : Nat := laneScratch% 2522399467549
def v1289 : Nat := laneScratch% 2522399467550
def v1290 : Nat := laneScratch% 2522399467551
def v1291 : Nat := laneScratch% 2522399467552
def v1292 : Nat := laneScratch% 2522399467553
def v1293 : Nat := laneScratch% 2522399467554
def v1294 : Nat := laneScratch% 2522399467555
def v1295 : Nat := laneScratch% 2522399467556
def v1296 : Nat := laneScratch% 2522399467557
def v1297 : Nat := laneScratch% 2522399467558
def v1298 : Nat := laneScratch% 2522399467559
def v1299 : Nat := laneScratch% 2522399467560
def v1300 : Nat := laneScratch% 2522399467561
def v1301 : Nat := laneScratch% 2522399467562
def r : Triple := ⟨(Int.ofNat (laneScratch% 2522399467563)),(Int.ofNat (laneScratch% 2522399467564)),(Int.ofNat (laneScratch% 2522399467565))⟩
def cols : List Nat := [v1260,v1261,v1262,v1263,v1264,v1265,v1266,v1267,v1268,v1269,v1270,v1271,v1272,v1273,v1274,v1275,v1276,v1277,v1278,v1279,v1280,v1281,v1282,v1283,v1284,v1285,v1286,v1287,v1288,v1289,v1290,v1291,v1292,v1293,v1294,v1295,v1296,v1297,v1298,v1299,v1300,v1301]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1260N42
