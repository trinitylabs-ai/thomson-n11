import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1302N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1302 : Nat := laneScratch% 2522751832065
def v1303 : Nat := laneScratch% 2522751832066
def v1304 : Nat := laneScratch% 2522751832067
def v1305 : Nat := laneScratch% 2522751832068
def v1306 : Nat := laneScratch% 2522751832069
def v1307 : Nat := laneScratch% 2522751832070
def v1308 : Nat := laneScratch% 2522751832071
def v1309 : Nat := laneScratch% 2522751832072
def v1310 : Nat := laneScratch% 2522751832073
def v1311 : Nat := laneScratch% 2522751832074
def v1312 : Nat := laneScratch% 2522751832075
def v1313 : Nat := laneScratch% 2522751832076
def v1314 : Nat := laneScratch% 2522751832077
def v1315 : Nat := laneScratch% 2522751832078
def v1316 : Nat := laneScratch% 2522751832079
def v1317 : Nat := laneScratch% 2522751832080
def v1318 : Nat := laneScratch% 2522751832081
def v1319 : Nat := laneScratch% 2522751832082
def v1320 : Nat := laneScratch% 2522751832083
def v1321 : Nat := laneScratch% 2522751832084
def v1322 : Nat := laneScratch% 2522751832085
def v1323 : Nat := laneScratch% 2522751832086
def v1324 : Nat := laneScratch% 2522751832087
def v1325 : Nat := laneScratch% 2522751832088
def v1326 : Nat := laneScratch% 2522751832089
def v1327 : Nat := laneScratch% 2522751832090
def v1328 : Nat := laneScratch% 2522751832091
def v1329 : Nat := laneScratch% 2522751832092
def v1330 : Nat := laneScratch% 2522751832093
def v1331 : Nat := laneScratch% 2522751832094
def v1332 : Nat := laneScratch% 2522751832095
def v1333 : Nat := laneScratch% 2522751832096
def v1334 : Nat := laneScratch% 2522751832097
def v1335 : Nat := laneScratch% 2522751832098
def v1336 : Nat := laneScratch% 2522751832099
def v1337 : Nat := laneScratch% 2522751832100
def v1338 : Nat := laneScratch% 2522751832101
def v1339 : Nat := laneScratch% 2522751832102
def v1340 : Nat := laneScratch% 2522751832103
def v1341 : Nat := laneScratch% 2522751832104
def v1342 : Nat := laneScratch% 2522751832105
def v1343 : Nat := laneScratch% 2522751832106
def r : Triple := ⟨(Int.ofNat (laneScratch% 2522751832107)),(Int.ofNat (laneScratch% 2522751832108)),(Int.ofNat (laneScratch% 2522751832109))⟩
def cols : List Nat := [v1302,v1303,v1304,v1305,v1306,v1307,v1308,v1309,v1310,v1311,v1312,v1313,v1314,v1315,v1316,v1317,v1318,v1319,v1320,v1321,v1322,v1323,v1324,v1325,v1326,v1327,v1328,v1329,v1330,v1331,v1332,v1333,v1334,v1335,v1336,v1337,v1338,v1339,v1340,v1341,v1342,v1343]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1302N42
