import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1260N37
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1260 : Nat := laneScratch% 2453679985665
def v1261 : Nat := laneScratch% 2453679985666
def v1262 : Nat := laneScratch% 2453679985667
def v1263 : Nat := laneScratch% 2453679985668
def v1264 : Nat := laneScratch% 2453679985669
def v1265 : Nat := laneScratch% 2453679985670
def v1266 : Nat := laneScratch% 2453679985671
def v1267 : Nat := laneScratch% 2453679985672
def v1268 : Nat := laneScratch% 2453679985673
def v1269 : Nat := laneScratch% 2453679985674
def v1270 : Nat := laneScratch% 2453679985675
def v1271 : Nat := laneScratch% 2453679985676
def v1272 : Nat := laneScratch% 2453679985677
def v1273 : Nat := laneScratch% 2453679985678
def v1274 : Nat := laneScratch% 2453679985679
def v1275 : Nat := laneScratch% 2453679985680
def v1276 : Nat := laneScratch% 2453679985681
def v1277 : Nat := laneScratch% 2453679985682
def v1278 : Nat := laneScratch% 2453679985683
def v1279 : Nat := laneScratch% 2453679985684
def v1280 : Nat := laneScratch% 2453679985685
def v1281 : Nat := laneScratch% 2453679985686
def v1282 : Nat := laneScratch% 2453679985687
def v1283 : Nat := laneScratch% 2453679985688
def v1284 : Nat := laneScratch% 2453679985689
def v1285 : Nat := laneScratch% 2453679985690
def v1286 : Nat := laneScratch% 2453679985691
def v1287 : Nat := laneScratch% 2453679985692
def v1288 : Nat := laneScratch% 2453679985693
def v1289 : Nat := laneScratch% 2453679985694
def v1290 : Nat := laneScratch% 2453679985695
def v1291 : Nat := laneScratch% 2453679985696
def v1292 : Nat := laneScratch% 2453679985697
def v1293 : Nat := laneScratch% 2453679985698
def v1294 : Nat := laneScratch% 2453679985699
def v1295 : Nat := laneScratch% 2453679985700
def v1296 : Nat := laneScratch% 2453679985701
def r : Triple := ⟨(Int.ofNat (laneScratch% 2453679985702)),(Int.ofNat (laneScratch% 2453679985703)),(Int.ofNat (laneScratch% 2453679985704))⟩
def cols : List Nat := [v1260,v1261,v1262,v1263,v1264,v1265,v1266,v1267,v1268,v1269,v1270,v1271,v1272,v1273,v1274,v1275,v1276,v1277,v1278,v1279,v1280,v1281,v1282,v1283,v1284,v1285,v1286,v1287,v1288,v1289,v1290,v1291,v1292,v1293,v1294,v1295,v1296]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1260N37
