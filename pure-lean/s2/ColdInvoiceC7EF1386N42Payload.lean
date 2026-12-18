import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1386N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1386 : Nat := laneScratch% 2523456561153
def v1387 : Nat := laneScratch% 2523456561154
def v1388 : Nat := laneScratch% 2523456561155
def v1389 : Nat := laneScratch% 2523456561156
def v1390 : Nat := laneScratch% 2523456561157
def v1391 : Nat := laneScratch% 2523456561158
def v1392 : Nat := laneScratch% 2523456561159
def v1393 : Nat := laneScratch% 2523456561160
def v1394 : Nat := laneScratch% 2523456561161
def v1395 : Nat := laneScratch% 2523456561162
def v1396 : Nat := laneScratch% 2523456561163
def v1397 : Nat := laneScratch% 2523456561164
def v1398 : Nat := laneScratch% 2523456561165
def v1399 : Nat := laneScratch% 2523456561166
def v1400 : Nat := laneScratch% 2523456561167
def v1401 : Nat := laneScratch% 2523456561168
def v1402 : Nat := laneScratch% 2523456561169
def v1403 : Nat := laneScratch% 2523456561170
def v1404 : Nat := laneScratch% 2523456561171
def v1405 : Nat := laneScratch% 2523456561172
def v1406 : Nat := laneScratch% 2523456561173
def v1407 : Nat := laneScratch% 2523456561174
def v1408 : Nat := laneScratch% 2523456561175
def v1409 : Nat := laneScratch% 2523456561176
def v1410 : Nat := laneScratch% 2523456561177
def v1411 : Nat := laneScratch% 2523456561178
def v1412 : Nat := laneScratch% 2523456561179
def v1413 : Nat := laneScratch% 2523456561180
def v1414 : Nat := laneScratch% 2523456561181
def v1415 : Nat := laneScratch% 2523456561182
def v1416 : Nat := laneScratch% 2523456561183
def v1417 : Nat := laneScratch% 2523456561184
def v1418 : Nat := laneScratch% 2523456561185
def v1419 : Nat := laneScratch% 2523456561186
def v1420 : Nat := laneScratch% 2523456561187
def v1421 : Nat := laneScratch% 2523456561188
def v1422 : Nat := laneScratch% 2523456561189
def v1423 : Nat := laneScratch% 2523456561190
def v1424 : Nat := laneScratch% 2523456561191
def v1425 : Nat := laneScratch% 2523456561192
def v1426 : Nat := laneScratch% 2523456561193
def v1427 : Nat := laneScratch% 2523456561194
def r : Triple := ⟨(Int.ofNat (laneScratch% 2523456561195)),(Int.ofNat (laneScratch% 2523456561196)),(Int.ofNat (laneScratch% 2523456561197))⟩
def cols : List Nat := [v1386,v1387,v1388,v1389,v1390,v1391,v1392,v1393,v1394,v1395,v1396,v1397,v1398,v1399,v1400,v1401,v1402,v1403,v1404,v1405,v1406,v1407,v1408,v1409,v1410,v1411,v1412,v1413,v1414,v1415,v1416,v1417,v1418,v1419,v1420,v1421,v1422,v1423,v1424,v1425,v1426,v1427]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1386N42
