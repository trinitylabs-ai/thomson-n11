import LinearFace

namespace Thomson.Graph18.Linear
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real

set_option maxHeartbeats 2000000

private theorem inside {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Fin 11} (h : i ≠ j) (hl : 2*h18-1 ≤ dot (p i) (p j)) :
    Inside left18 right18 (dot (p i) (p j)) := by
  have hc : dot (p i) (p j) ≤ 5667263/10000000 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hp.2.2.2.2.2.1 i j h
    · rw [dot_comm']; exact hp.2.2.2.2.2.1 j i h
  unfold h18 at hl
  unfold Inside
  norm_num [left18,right18]
  constructor <;> linarith only [hc,hl]

private theorem θ_eq (p : Configuration 11) (i a b : Fin 11) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) =
      arccos (cosGap p i a b) := by
  unfold θ cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

def Complete (row : Plane) : Prop :=
  ∀ x y z, Inside left18 right18 x → Inside left18 right18 y → Inside left18 right18 z →
    0 ≤ shifted h18 x y z → bound row x y z

theorem ofTrace (p : Plane) (t : Tree)
    (h : eval t p left18 right18 left18 right18 left18 right18 = true) : Complete p :=
  fun _ _ _ hx hy hz hg => sound t hx hy hz hg h

theorem face {r : Plane} (cert : Complete r) {p : Configuration 11} {fs : List Face}
    (hp : physical p fs) {f : Face} (hf : f ∈ fs) {i j k : Fin 11}
    (hi : i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2)
    (hk : k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (r.dx:ℝ)*dot (p j) (p k) + (r.dy:ℝ)*dot (p i) (p k) + (r.dz:ℝ)*dot (p i) (p j) +
    fee r.ax (arccos (cosGap p i j k)) + fee r.ay (arccos (cosGap p j i k)) +
    fee r.az (arccos (cosGap p k i j)) ≤ (r.cap:ℝ) := by
  obtain ⟨ha,hg⟩ := face_bounds hp hf hj hk hi
  have hX := inside hp hjk ha
  have hY := inside hp hik (face_bounds hp hf hi hk hj).1
  have hZ := inside hp hij (face_bounds hp hf hi hj hk).1
  rw [dot_comm' (p j) (p i), dot_comm' (p k) (p i)] at hg
  have hg' : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    convert hg using 1
    unfold shifted
    ring
  have hji := θ_eq p j i k
  have hki := θ_eq p k i j
  rw [dot_comm' (p j) (p i)] at hji
  rw [dot_comm' (p k) (p i),dot_comm' (p k) (p j)] at hki
  have hh := cert _ _ _ hX hY hZ hg'
  rw [bound,θ_eq p i j k,hji,hki] at hh
  exact hh

end Thomson.Graph18.Linear
#print axioms Thomson.Graph18.Linear.face
namespace Thomson.Graph18.Belt
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real Thomson.Graph18.Linear

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def f0 : Plane := ⟨1550,0,0,1000,0,0,2120⟩
def t0 : Tree := (.x (.x (.x (.y (.pay 2032 0 0) (.z (.pay 2032 0 0) (.y (.pay 2227 0 0) (.z (.pay 2227 0 0) (.y (.pay 2366 0 0) (.z (.pay 2366 0 0) (.x (.y (.x (.pay 2456 0 0) (.pay 2404 0 0)) (.z (.x .empty (.pay 2404 0 0)) .empty)) (.x (.x (.x (.x (.y (.pay 2355 0 0) (.z (.pay 2355 0 0) .empty)) (.x (.y (.pay 2349 0 0) (.z (.pay 2349 0 0) .empty)) (.y (.pay 2346 0 0) (.z (.pay 2346 0 0) (.y (.pay 2391 0 0) .empty))))) (.x (.y (.pay 2343 0 0) (.z (.pay 2343 0 0) (.y (.pay 2388 0 0) .empty))) (.x (.pay 2431 0 0) (.pay 2427 0 0)))) (.x (.x (.pay 2424 0 0) (.pay 2417 0 0)) (.pay 2411 0 0))) (.x (.x (.pay 2398 0 0) (.pay 2385 0 0)) (.x (.pay 2372 0 0) (.pay 2359 0 0))))))))))) (.x (.x (.y (.pay 1898 0 0) (.z (.pay 1898 0 0) (.x (.pay 2347 0 0) (.pay 2322 0 0)))) (.y (.pay 1865 0 0) (.z (.pay 1865 0 0) (.x (.pay 2298 0 0) (.pay 2274 0 0))))) (.x (.pay 2251 0 0) (.pay 2206 0 0)))) (.x (.x (.x (.pay 2162 0 0) (.pay 2119 0 0)) (.x (.pay 2077 0 0) (.pay 2035 0 0))) (.x (.x (.pay 1995 0 0) (.pay 1955 0 0)) (.x (.pay 1916 0 0) (.pay 1877 0 0))))) (.x (.x (.x (.x (.pay 1838 0 0) (.pay 1800 0 0)) (.x (.pay 1762 0 0) (.pay 1724 0 0))) (.x (.x (.pay 1687 0 0) (.pay 1650 0 0)) (.x (.pay 1612 0 0) (.y (.pay 1353 0 0) (.pay 1585 0 0))))) (.x (.y (.pay 1327 0 0) (.z (.pay 1323 0 0) (.x (.x (.x (.pay 1559 0 0) (.pay 1546 0 0)) (.x (.y (.pay 1413 0 0) (.z (.pay 1401 0 0) (.pay 1523 0 0))) (.y (.pay 1400 0 0) (.z (.pay 1387 0 0) (.y (.pay 1441 0 0) (.pay 1503 0 0)))))) (.y (.pay 1387 0 0) (.z (.pay 1373 0 0) (.y (.pay 1427 0 0) (.x (.x (.z (.pay 1417 0 0) (.pay 1482 0 0)) (.z (.pay 1401 0 0) (.pay 1465 0 0))) (.z (.pay 1386 0 0) (.x (.y (.pay 1411 0 0) (.pay 1444 0 0)) (.y (.pay 1395 0 0) (.pay 1427 0 0))))))))))) (.y (.pay 1220 0 0) (.z (.pay 1214 0 0) (.x (.y (.pay 1333 0 0) (.z (.pay 1316 0 0) (.y (.x (.pay 1367 0 0) (.pay 1336 0 0)) (.z (.y (.pay 1324 0 0) (.pay 1345 0 0)) (.x (.x (.x (.pay 1416 0 0) (.pay 1408 0 0)) (.x (.pay 1399 0 0) (.y (.pay 1353 0 0) (.pay 1384 0 0)))) (.y (.pay 1345 0 0) (.x (.z (.pay 1336 0 0) (.pay 1367 0 0)) (.x (.pay 1358 0 0) (.pay 1349 0 0))))))))) (.y (.z (.pay 1196 0 0) (.pay 1257 0 0)) (.z (.pay 1257 0 0) (.y (.x (.pay 1306 0 0) (.z (.pay 1216 0 0) (.pay 1257 0 0))) (.z (.x (.pay 1290 0 0) (.pay 1257 0 0)) (.x (.y (.z (.pay 1276 0 0) (.pay 1301 0 0)) (.z (.pay 1301 0 0) (.x (.y (.pay 1311 0 0) (.pay 1326 0 0)) (.y (.pay 1293 0 0) (.pay 1308 0 0))))) (.y (.z (.pay 1241 0 0) (.pay 1266 0 0)) (.z (.pay 1266 0 0) (.x (.y (.pay 1275 0 0) (.pay 1290 0 0)) (.y (.pay 1257 0 0) (.pay 1271 0 0))))))))))))))))
theorem cert0 : Complete f0 := ofTrace _ t0 (by decide +kernel)
def f1 : Plane := ⟨-1550,1150,1150,-1000,0,0,2550⟩
def t1 : Tree := (.x (.x (.y (.z (.pay 1621 0 0) (.y (.x (.pay 1611 0 0) (.pay 1737 0 0)) (.x (.y (.pay 1493 0 0) (.x (.z (.pay 1411 0 0) (.pay 1383 0 0)) (.z (.pay 1464 0 0) (.pay 1439 0 0)))) (.x (.z (.pay 1539 0 0) (.pay 1541 0 0)) (.pay 1597 0 0))))) (.z (.z (.x (.pay 1611 0 0) (.pay 1737 0 0)) (.x (.z (.pay 1493 0 0) (.x (.y (.pay 1411 0 0) (.pay 1383 0 0)) (.y (.pay 1464 0 0) (.pay 1439 0 0)))) (.x (.y (.pay 1539 0 0) (.pay 1541 0 0)) (.pay 1597 0 0)))) (.y (.z (.x (.x (.y (.pay 1391 0 0) (.pay 1367 0 0)) (.pay 1444 0 0)) (.y (.pay 1549 0 0) (.pay 1530 0 0))) (.x (.y (.z (.x (.pay 1339 0 0) (.pay 1396 0 0)) (.x (.y (.pay 1304 0 0) (.z (.pay 1271 0 0) (.pay 1246 0 0))) (.z (.pay 1364 0 0) (.pay 1345 0 0)))) (.z (.x (.y (.pay 1289 0 0) (.pay 1261 0 0)) (.y (.pay 1348 0 0) (.pay 1321 0 0))) (.x (.y (.z (.pay 1237 0 0) (.pay 1207 0 0)) (.z (.pay 1200 0 0) (.y (.pay 1164 0 0) (.pay 1142 0 0)))) (.y (.z (.pay 1300 0 0) (.pay 1272 0 0)) (.z (.pay 1265 0 0) (.x (.pay 1199 0 0) (.pay 1232 0 0))))))) (.y (.x (.z (.pay 1452 0 0) (.pay 1424 0 0)) (.z (.pay 1508 0 0) (.pay 1482 0 0))) (.z (.x (.pay 1406 0 0) (.pay 1463 0 0)) (.x (.y (.pay 1362 0 0) (.z (.pay 1329 0 0) (.pay 1299 0 0))) (.y (.pay 1423 0 0) (.z (.pay 1391 0 0) (.pay 1363 0 0)))))))) (.z (.x (.z (.y (.x (.pay 1339 0 0) (.pay 1396 0 0)) (.x (.z (.pay 1304 0 0) (.y (.pay 1271 0 0) (.pay 1246 0 0))) (.y (.pay 1364 0 0) (.pay 1345 0 0)))) (.y (.x (.y (.pay 1289 0 0) (.pay 1264 0 0)) (.y (.pay 1348 0 0) (.pay 1325 0 0))) (.x (.z (.y (.pay 1237 0 0) (.pay 1207 0 0)) (.y (.pay 1200 0 0) (.y (.pay 1164 0 0) (.pay 1144 0 0)))) (.z (.y (.pay 1300 0 0) (.pay 1272 0 0)) (.y (.pay 1265 0 0) (.x (.pay 1199 0 0) (.pay 1232 0 0))))))) (.z (.x (.y (.pay 1452 0 0) (.pay 1424 0 0)) (.y (.pay 1508 0 0) (.pay 1482 0 0))) (.y (.x (.pay 1406 0 0) (.pay 1463 0 0)) (.x (.z (.pay 1362 0 0) (.y (.pay 1329 0 0) (.pay 1299 0 0))) (.z (.pay 1423 0 0) (.y (.pay 1391 0 0) (.pay 1363 0 0))))))) (.x (.y (.z (.x (.y (.z (.pay 1231 0 0) (.pay 1197 0 0)) (.z (.pay 1197 0 0) (.y (.pay 1159 0 0) (.pay 1138 0 0)))) (.y (.z (.pay 1293 0 0) (.pay 1262 0 0)) (.z (.pay 1262 0 0) (.pay 1226 0 0)))) (.x (.y (.z (.z (.pay 1160 0 0) (.pay 1140 0 0)) (.x (.pay 1082 0 0) (.pay 1118 0 0))) (.z (.y (.pay 1116 0 0) (.pay 1092 0 0)) (.x (.pay 1029 0 0) (.pay 1067 0 0)))) (.y (.z (.pay 1228 0 0) (.x (.pay 1154 0 0) (.pay 1189 0 0))) (.z (.x (.pay 1151 0 0) (.pay 1186 0 0)) (.x (.pay 1105 0 0) (.pay 1141 0 0)))))) (.z (.x (.z (.y (.y (.pay 1160 0 0) (.pay 1140 0 0)) (.x (.pay 1082 0 0) (.pay 1118 0 0))) (.y (.y (.pay 1116 0 0) (.pay 1092 0 0)) (.x (.pay 1029 0 0) (.pay 1067 0 0)))) (.z (.y (.pay 1228 0 0) (.x (.pay 1154 0 0) (.pay 1189 0 0))) (.y (.x (.pay 1151 0 0) (.pay 1186 0 0)) (.x (.pay 1105 0 0) (.pay 1141 0 0))))) (.x (.y (.z (.x (.pay 1028 0 0) (.pay 1066 0 0)) (.x .empty (.pay 1009 0 0))) (.z (.x .empty (.pay 1009 0 0)) .empty)) (.y (.z (.x (.pay 1104 0 0) (.pay 1140 0 0)) (.x (.pay 1049 0 0) (.pay 1088 0 0))) (.z (.x (.pay 1049 0 0) (.pay 1088 0 0)) (.x (.pay 986 0 0) (.pay 1027 0 0))))))) (.y (.z (.x (.y (.pay 1354 0 0) (.z (.pay 1325 0 0) (.pay 1291 0 0))) (.y (.pay 1414 0 0) (.pay 1387 0 0))) (.x (.y (.z (.pay 1293 0 0) (.z (.pay 1257 0 0) (.pay 1238 0 0))) (.z (.y (.pay 1254 0 0) (.pay 1233 0 0)) (.y (.pay 1213 0 0) (.pay 1189 0 0)))) (.y (.z (.pay 1357 0 0) (.pay 1324 0 0)) (.z (.pay 1321 0 0) (.x (.pay 1248 0 0) (.pay 1282 0 0)))))) (.z (.x (.z (.y (.pay 1293 0 0) (.y (.pay 1257 0 0) (.pay 1238 0 0))) (.y (.y (.pay 1254 0 0) (.pay 1234 0 0)) (.y (.pay 1213 0 0) (.pay 1190 0 0)))) (.z (.y (.pay 1357 0 0) (.pay 1324 0 0)) (.y (.pay 1321 0 0) (.x (.pay 1248 0 0) (.pay 1282 0 0))))) (.x (.y (.z (.y (.pay 1211 0 0) (.pay 1188 0 0)) (.x (.pay 1126 0 0) (.pay 1163 0 0))) (.z (.x (.pay 1126 0 0) (.pay 1163 0 0)) (.x (.pay 1068 0 0) (.pay 1107 0 0)))) (.y (.z (.x (.pay 1246 0 0) (.pay 1281 0 0)) (.x (.pay 1200 0 0) (.pay 1236 0 0))) (.z (.x (.pay 1200 0 0) (.pay 1236 0 0)) (.x (.pay 1146 0 0) (.pay 1184 0 0)))))))))))) (.y (.y (.x (.pay 1866 0 0) (.pay 1999 0 0)) (.x (.x (.pay 1685 0 0) (.pay 1748 0 0)) (.z (.pay 1834 0 0) (.pay 1846 0 0)))) (.z (.z (.x (.pay 1866 0 0) (.pay 1999 0 0)) (.x (.z (.pay 1718 0 0) (.pay 1684 0 0)) (.pay 1846 0 0))) (.y (.z (.x (.pay 1659 0 0) (.pay 1777 0 0)) (.x (.y (.x (.pay 1563 0 0) (.pay 1620 0 0)) (.z (.pay 1577 0 0) (.x (.z (.pay 1483 0 0) (.pay 1463 0 0)) (.pay 1543 0 0)))) (.y (.z (.pay 1739 0 0) (.pay 1726 0 0)) (.x (.z (.pay 1636 0 0) (.pay 1603 0 0)) (.z (.pay 1698 0 0) (.pay 1668 0 0)))))) (.z (.x (.z (.x (.pay 1563 0 0) (.pay 1620 0 0)) (.y (.pay 1577 0 0) (.x (.y (.pay 1483 0 0) (.pay 1463 0 0)) (.pay 1543 0 0)))) (.z (.y (.pay 1739 0 0) (.pay 1726 0 0)) (.x (.y (.pay 1636 0 0) (.pay 1603 0 0)) (.y (.pay 1698 0 0) (.pay 1668 0 0))))) (.x (.y (.z (.x (.y (.pay 1474 0 0) (.pay 1448 0 0)) (.pay 1533 0 0)) (.x (.y (.z (.pay 1420 0 0) (.pay 1390 0 0)) (.z (.pay 1386 0 0) (.y (.pay 1350 0 0) (.pay 1329 0 0)))) (.y (.pay 1483 0 0) (.z (.pay 1450 0 0) (.pay 1417 0 0))))) (.z (.x (.z (.y (.pay 1420 0 0) (.pay 1390 0 0)) (.y (.pay 1386 0 0) (.y (.pay 1350 0 0) (.pay 1331 0 0)))) (.z (.pay 1483 0 0) (.y (.pay 1450 0 0) (.pay 1417 0 0)))) (.x (.y (.z (.pay 1348 0 0) (.y (.pay 1307 0 0) (.pay 1284 0 0))) (.z (.y (.pay 1307 0 0) (.pay 1284 0 0)) (.x (.pay 1222 0 0) (.pay 1259 0 0)))) (.y (.z (.pay 1415 0 0) (.x (.pay 1342 0 0) (.pay 1376 0 0))) (.z (.x (.pay 1342 0 0) (.pay 1376 0 0)) (.x (.pay 1295 0 0) (.pay 1332 0 0))))))) (.y (.z (.x (.pay 1591 0 0) (.pay 1654 0 0)) (.x (.y (.pay 1545 0 0) (.z (.pay 1514 0 0) (.pay 1483 0 0))) (.z (.pay 1607 0 0) (.pay 1583 0 0)))) (.z (.x (.z (.pay 1545 0 0) (.y (.pay 1514 0 0) (.pay 1483 0 0))) (.y (.pay 1607 0 0) (.pay 1583 0 0))) (.x (.y (.z (.pay 1481 0 0) (.pay 1445 0 0)) (.z (.pay 1445 0 0) (.x (.pay 1367 0 0) (.pay 1403 0 0)))) (.y (.z (.pay 1546 0 0) (.pay 1512 0 0)) (.z (.pay 1512 0 0) (.x (.pay 1438 0 0) (.pay 1473 0 0))))))))))))) (.x (.y (.y (.x (.pay 2140 0 0) (.pay 2292 0 0)) (.x (.pay 2008 0 0) (.pay 2147 0 0))) (.z (.z (.x (.pay 2140 0 0) (.pay 2292 0 0)) (.x (.pay 1977 0 0) (.pay 2114 0 0))) (.y (.z (.x (.pay 1898 0 0) (.pay 2023 0 0)) (.x (.y (.pay 1879 0 0) (.x (.pay 1771 0 0) (.pay 1838 0 0))) (.x (.z (.pay 1934 0 0) (.pay 1934 0 0)) (.z (.pay 1999 0 0) (.pay 2005 0 0))))) (.z (.x (.z (.pay 1879 0 0) (.x (.pay 1771 0 0) (.pay 1838 0 0))) (.x (.y (.pay 1934 0 0) (.pay 1934 0 0)) (.y (.pay 1999 0 0) (.pay 2005 0 0)))) (.x (.y (.z (.x (.pay 1720 0 0) (.pay 1785 0 0)) (.x (.z (.pay 1674 0 0) (.pay 1650 0 0)) (.z (.pay 1741 0 0) (.pay 1720 0 0)))) (.z (.x (.y (.pay 1674 0 0) (.pay 1650 0 0)) (.y (.pay 1741 0 0) (.pay 1720 0 0))) (.x (.y (.z (.pay 1611 0 0) (.pay 1579 0 0)) (.z (.pay 1579 0 0) (.pay 1543 0 0))) (.y (.pay 1683 0 0) (.z (.pay 1649 0 0) (.pay 1612 0 0)))))) (.y (.z (.pay 1919 0 0) (.x (.pay 1817 0 0) (.pay 1888 0 0))) (.z (.x (.pay 1817 0 0) (.pay 1888 0 0)) (.x (.y (.pay 1755 0 0) (.z (.pay 1721 0 0) (.pay 1687 0 0))) (.y (.pay 1828 0 0) (.z (.pay 1794 0 0) (.pay 1762 0 0))))))))))) (.y (.y (.x (.pay 2465 0 0) (.pay 2680 0 0)) (.x (.pay 2298 0 0) (.pay 2470 0 0))) (.z (.z (.x (.pay 2465 0 0) (.pay 2680 0 0)) (.x (.pay 2262 0 0) (.pay 2428 0 0))) (.y (.z (.pay 2297 0 0) (.x (.x (.z (.pay 2067 0 0) (.pay 2078 0 0)) (.z (.pay 2137 0 0) (.pay 2153 0 0))) (.x (.z (.pay 2209 0 0) (.pay 2232 0 0)) (.z (.pay 2285 0 0) (.pay 2315 0 0))))) (.z (.x (.x (.y (.pay 2067 0 0) (.pay 2078 0 0)) (.y (.pay 2137 0 0) (.pay 2153 0 0))) (.x (.y (.pay 2209 0 0) (.pay 2232 0 0)) (.y (.pay 2285 0 0) (.pay 2315 0 0)))) (.x (.y (.z (.pay 2058 0 0) (.x (.pay 1961 0 0) (.pay 2037 0 0))) (.z (.x (.pay 1961 0 0) (.pay 2037 0 0)) (.x (.y (.pay 1903 0 0) (.z (.pay 1868 0 0) (.pay 1838 0 0))) (.y (.pay 1978 0 0) (.z (.pay 1943 0 0) (.pay 1916 0 0)))))) (.y (.z (.pay 2207 0 0) (.x (.pay 2114 0 0) (.pay 2195 0 0))) (.z (.x (.pay 2114 0 0) (.pay 2195 0 0)) (.x (.y (.pay 2057 0 0) (.z (.pay 2020 0 0) (.pay 1995 0 0))) (.y (.pay 2138 0 0) (.z (.pay 2099 0 0) (.pay 2076 0 0)))))))))))))
theorem cert1 : Complete f1 := ofTrace _ t1 (by decide +kernel)
def f2 : Plane := ⟨-1150,0,0,-1000,0,0,1850⟩
def t2 : Tree := (.x (.x (.x (.pay 1611 0 0) (.x (.pay 1686 0 0) (.pay 1761 0 0))) (.x (.x (.pay 1837 0 0) (.pay 1914 0 0)) (.x (.x (.pay 1954 0 0) (.pay 1993 0 0)) (.x (.pay 2034 0 0) (.x (.pay 2054 0 0) (.pay 2075 0 0)))))) (.x (.x (.x (.x (.y (.pay 2033 0 0) (.z (.pay 2033 0 0) (.pay 1862 0 0))) (.y (.pay 2068 0 0) (.z (.pay 2068 0 0) (.pay 1901 0 0)))) (.y (.pay 2140 0 0) (.z (.pay 2140 0 0) (.pay 1980 0 0)))) (.x (.y (.x (.pay 2176 0 0) (.pay 2214 0 0)) (.z (.x (.pay 2176 0 0) (.pay 2214 0 0)) (.pay 2061 0 0))) (.y (.x (.pay 2252 0 0) (.pay 2292 0 0)) (.z (.x (.pay 2252 0 0) (.pay 2292 0 0)) (.pay 2145 0 0))))) (.x (.y (.x (.x (.z (.pay 2093 0 0) (.x (.pay 2312 0 0) (.pay 2333 0 0))) (.z (.pay 2123 0 0) (.x (.pay 2354 0 0) (.y (.z (.pay 2210 0 0) (.x (.pay 2364 0 0) (.pay 2375 0 0))) (.pay 2186 0 0))))) (.z (.pay 2185 0 0) (.y (.z (.pay 2279 0 0) (.z (.pay 2355 0 0) (.y (.x (.x (.x (.pay 2386 0 0) (.x (.pay 2391 0 0) (.pay 2397 0 0))) (.x (.x (.z (.pay 2347 0 0) (.y (.x (.pay 2400 0 0) (.pay 2402 0 0)) (.pay 2344 0 0))) (.x (.pay 2405 0 0) (.z (.pay 2352 0 0) (.y (.y .empty (.pay 2378 0 0)) (.pay 2349 0 0))))) (.z (.pay 2363 0 0) (.y (.y .empty (.pay 2389 0 0)) (.pay 2360 0 0))))) (.z (.pay 2404 0 0) (.y (.y .empty (.x (.pay 2411 0 0) (.x (.pay 2422 0 0) (.pay 2433 0 0)))) (.pay 2403 0 0)))) (.pay 2347 0 0)))) (.pay 2262 0 0)))) (.z (.x (.x (.x (.pay 2312 0 0) (.pay 2333 0 0)) (.x (.pay 2354 0 0) (.y (.pay 2210 0 0) (.z (.x (.pay 2364 0 0) (.pay 2375 0 0)) (.pay 2186 0 0))))) (.y (.pay 2279 0 0) (.z (.y (.pay 2355 0 0) (.z (.x (.x (.x (.pay 2386 0 0) (.x (.pay 2391 0 0) (.pay 2397 0 0))) (.x (.x (.y (.pay 2347 0 0) (.z (.x (.pay 2400 0 0) (.pay 2402 0 0)) (.pay 2344 0 0))) (.x (.pay 2405 0 0) (.y (.pay 2352 0 0) (.z (.z .empty (.pay 2378 0 0)) (.pay 2349 0 0))))) (.y (.pay 2363 0 0) (.z (.z .empty (.pay 2389 0 0)) (.pay 2360 0 0))))) (.y (.pay 2404 0 0) (.z (.z .empty (.x (.pay 2411 0 0) (.x (.pay 2422 0 0) (.pay 2433 0 0)))) (.pay 2403 0 0)))) (.pay 2347 0 0))) (.pay 2262 0 0)))) (.pay 2328 0 0))) (.y (.z (.pay 2317 0 0) (.y (.z (.pay 2429 0 0) (.x (.z (.pay 2437 0 0) (.y (.x (.y (.z (.x (.pay 2426 0 0) (.pay 2448 0 0)) (.y .empty (.x (.x (.pay 2444 0 0) (.y .empty (.pay 2440 0 0))) (.z (.pay 2448 0 0) .empty)))) (.x (.pay 2425 0 0) (.pay 2447 0 0))) (.z (.x (.pay 2470 0 0) (.x (.pay 2482 0 0) (.pay 2494 0 0))) (.y (.z (.y .empty (.x (.pay 2470 0 0) .empty)) .empty) (.x (.pay 2471 0 0) (.x (.pay 2482 0 0) (.pay 2494 0 0)))))) (.pay 2433 0 0))) (.z (.x (.pay 2480 0 0) (.pay 2526 0 0)) (.y (.x (.z (.x (.x (.x (.pay 2499 0 0) (.pay 2505 0 0)) (.x (.y (.y .empty (.pay 2480 0 0)) (.pay 2452 0 0)) (.x (.pay 2514 0 0) (.y (.y .empty (.pay 2486 0 0)) (.pay 2457 0 0))))) (.y (.z (.pay 2509 0 0) .empty) (.pay 2480 0 0))) (.y .empty (.x (.x (.x (.pay 2500 0 0) (.pay 2506 0 0)) (.x (.x (.pay 2510 0 0) (.x (.pay 2511 0 0) (.pay 2513 0 0))) (.x (.x (.pay 2514 0 0) (.y (.z (.pay 2483 0 0) (.z (.pay 2499 0 0) .empty)) (.pay 2483 0 0))) (.x (.y (.z (.pay 2485 0 0) (.z (.pay 2500 0 0) .empty)) (.pay 2485 0 0)) (.y (.z (.pay 2486 0 0) (.z (.pay 2502 0 0) .empty)) (.pay 2486 0 0)))))) (.y (.z (.pay 2510 0 0) (.z (.y .empty (.pay 2510 0 0)) .empty)) (.pay 2510 0 0))))) (.z (.y (.z (.y .empty (.pay 2526 0 0)) .empty) (.pay 2527 0 0)) (.y .empty (.x (.z (.x (.pay 2522 0 0) (.pay 2534 0 0)) (.y .empty (.x (.pay 2523 0 0) (.pay 2535 0 0)))) (.z (.x (.pay 2547 0 0) (.y .empty (.pay 2527 0 0))) (.y .empty (.x (.x (.pay 2541 0 0) (.pay 2548 0 0)) (.y .empty (.pay 2544 0 0))))))))) (.x (.pay 2479 0 0) (.pay 2527 0 0)))))) (.pay 2428 0 0))) (.z (.y (.pay 2429 0 0) (.z (.x (.y (.pay 2437 0 0) (.z (.x (.z (.y (.x (.pay 2426 0 0) (.pay 2448 0 0)) (.z .empty (.x (.x (.pay 2444 0 0) (.z .empty (.pay 2440 0 0))) (.y (.pay 2448 0 0) .empty)))) (.x (.pay 2425 0 0) (.pay 2447 0 0))) (.y (.x (.pay 2470 0 0) (.x (.pay 2482 0 0) (.pay 2494 0 0))) (.z (.y (.z .empty (.x (.pay 2470 0 0) .empty)) .empty) (.x (.pay 2471 0 0) (.x (.pay 2482 0 0) (.pay 2494 0 0)))))) (.pay 2433 0 0))) (.y (.x (.pay 2480 0 0) (.pay 2526 0 0)) (.z (.x (.y (.x (.x (.x (.pay 2499 0 0) (.pay 2505 0 0)) (.x (.z (.z .empty (.pay 2480 0 0)) (.pay 2452 0 0)) (.x (.pay 2514 0 0) (.z (.z .empty (.pay 2486 0 0)) (.pay 2457 0 0))))) (.z (.y (.pay 2509 0 0) .empty) (.pay 2480 0 0))) (.z .empty (.x (.x (.x (.pay 2500 0 0) (.pay 2506 0 0)) (.x (.x (.pay 2510 0 0) (.x (.pay 2511 0 0) (.pay 2513 0 0))) (.x (.x (.pay 2514 0 0) (.y (.pay 2483 0 0) (.z (.y (.pay 2499 0 0) .empty) (.pay 2483 0 0)))) (.x (.y (.pay 2485 0 0) (.z (.y (.pay 2500 0 0) .empty) (.pay 2485 0 0))) (.y (.pay 2486 0 0) (.z (.y (.pay 2502 0 0) .empty) (.pay 2486 0 0))))))) (.y (.pay 2510 0 0) (.z (.y (.z .empty (.pay 2510 0 0)) .empty) (.pay 2510 0 0)))))) (.y (.z (.y (.z .empty (.pay 2526 0 0)) .empty) (.pay 2527 0 0)) (.z .empty (.x (.y (.x (.pay 2522 0 0) (.pay 2534 0 0)) (.z .empty (.x (.pay 2523 0 0) (.pay 2535 0 0)))) (.y (.x (.pay 2547 0 0) (.z .empty (.pay 2527 0 0))) (.z .empty (.x (.x (.pay 2541 0 0) (.pay 2548 0 0)) (.z .empty (.pay 2544 0 0))))))))) (.x (.pay 2479 0 0) (.pay 2527 0 0))))) (.pay 2428 0 0))) (.y (.pay 2406 0 0) (.z (.pay 2344 0 0) (.pay 2313 0 0))))))))
theorem cert2 : Complete f2 := ofTrace _ t2 (by decide +kernel)
def fs259 : List Face := [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,5),(1,4,5),(2,3,6),(2,4,6),(3,5,6),(4,5,7),(4,6,8),(4,7,8),(5,6,9),(5,7,9),(6,8,9),(7,8,10),(7,9,10),(8,9,10)]
theorem belt (p : Configuration 11) (hp : physical p fs259) : False := by
  have turn := Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel)
  have e0 := turn 0
  have e4 := turn 4
  have e5 := turn 5
  have e6 := turn 6
  have e10 := turn 10

  rw [show fs259.filter (fun f => hasVertex f 0) = [(0,1,2),(0,1,3),(0,2,3)] by decide +kernel] at e0
  change arccos (cosGap p 0 1 2) + (arccos (cosGap p 0 1 3) + (arccos (cosGap p 0 2 3) + (0))) = 2 * π at e0
  rw [show fs259.filter (fun f => hasVertex f 4) = [(1,2,4),(1,4,5),(2,4,6),(4,5,7),(4,6,8),(4,7,8)] by decide +kernel] at e4
  change arccos (cosGap p 4 1 2) + (arccos (cosGap p 4 5 1) + (arccos (cosGap p 4 6 2) + (arccos (cosGap p 4 5 7) + (arccos (cosGap p 4 6 8) + (arccos (cosGap p 4 7 8) + (0)))))) = 2 * π at e4
  rw [show fs259.filter (fun f => hasVertex f 5) = [(1,3,5),(1,4,5),(3,5,6),(4,5,7),(5,6,9),(5,7,9)] by decide +kernel] at e5
  change arccos (cosGap p 5 1 3) + (arccos (cosGap p 5 1 4) + (arccos (cosGap p 5 6 3) + (arccos (cosGap p 5 7 4) + (arccos (cosGap p 5 6 9) + (arccos (cosGap p 5 7 9) + (0)))))) = 2 * π at e5
  rw [show fs259.filter (fun f => hasVertex f 6) = [(2,3,6),(2,4,6),(3,5,6),(4,6,8),(5,6,9),(6,8,9)] by decide +kernel] at e6
  change arccos (cosGap p 6 2 3) + (arccos (cosGap p 6 2 4) + (arccos (cosGap p 6 3 5) + (arccos (cosGap p 6 8 4) + (arccos (cosGap p 6 9 5) + (arccos (cosGap p 6 8 9) + (0)))))) = 2 * π at e6
  rw [show fs259.filter (fun f => hasVertex f 10) = [(7,8,10),(7,9,10),(8,9,10)] by decide +kernel] at e10
  change arccos (cosGap p 10 7 8) + (arccos (cosGap p 10 7 9) + (arccos (cosGap p 10 8 9) + (0))) = 2 * π at e10
  simp only [add_zero] at e0 e4 e5 e6 e10
  have r0_0 := Linear.face cert0 hp (f:=(0,1,2)) (i:=0) (j:=1) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1_0 := Linear.face cert0 hp (f:=(0,1,3)) (i:=0) (j:=1) (k:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2_0 := Linear.face cert0 hp (f:=(0,2,3)) (i:=0) (j:=2) (k:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3_4 := Linear.face cert1 hp (f:=(1,2,4)) (i:=4) (j:=1) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [dot_comm' (p 4) (p 2)] at r3_4
  rw [dot_comm' (p 4) (p 1)] at r3_4
  have r4_5 := Linear.face cert1 hp (f:=(1,3,5)) (i:=5) (j:=1) (k:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [dot_comm' (p 5) (p 3)] at r4_5
  rw [dot_comm' (p 5) (p 1)] at r4_5
  have r5_4 := Linear.face cert2 hp (f:=(1,4,5)) (i:=4) (j:=1) (k:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 4 5 1] at e4
  have r5_5 := Linear.face cert2 hp (f:=(1,4,5)) (i:=5) (j:=1) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6_6 := Linear.face cert1 hp (f:=(2,3,6)) (i:=6) (j:=2) (k:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [dot_comm' (p 6) (p 3)] at r6_6
  rw [dot_comm' (p 6) (p 2)] at r6_6
  have r7_4 := Linear.face cert2 hp (f:=(2,4,6)) (i:=4) (j:=2) (k:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 4 6 2] at e4
  have r7_6 := Linear.face cert2 hp (f:=(2,4,6)) (i:=6) (j:=2) (k:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r8_5 := Linear.face cert2 hp (f:=(3,5,6)) (i:=5) (j:=3) (k:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 5 6 3] at e5
  have r8_6 := Linear.face cert2 hp (f:=(3,5,6)) (i:=6) (j:=3) (k:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r9_4 := Linear.face cert2 hp (f:=(4,5,7)) (i:=4) (j:=5) (k:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r9_5 := Linear.face cert2 hp (f:=(4,5,7)) (i:=5) (j:=4) (k:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 5 7 4] at e5
  have r10_4 := Linear.face cert2 hp (f:=(4,6,8)) (i:=4) (j:=6) (k:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r10_6 := Linear.face cert2 hp (f:=(4,6,8)) (i:=6) (j:=4) (k:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 6 8 4] at e6
  have r11_4 := Linear.face cert1 hp (f:=(4,7,8)) (i:=4) (j:=7) (k:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12_5 := Linear.face cert2 hp (f:=(5,6,9)) (i:=5) (j:=6) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12_6 := Linear.face cert2 hp (f:=(5,6,9)) (i:=6) (j:=5) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cosGap_symm p 6 9 5] at e6
  have r13_5 := Linear.face cert1 hp (f:=(5,7,9)) (i:=5) (j:=7) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14_6 := Linear.face cert1 hp (f:=(6,8,9)) (i:=6) (j:=8) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15_10 := Linear.face cert0 hp (f:=(7,8,10)) (i:=10) (j:=7) (k:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r16_10 := Linear.face cert0 hp (f:=(7,9,10)) (i:=10) (j:=7) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r17_10 := Linear.face cert0 hp (f:=(8,9,10)) (i:=10) (j:=8) (k:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [fee,f0,f1,f2] at r0_0 r1_0 r2_0 r3_4 r4_5 r5_4 r5_5 r6_6 r7_4 r7_6 r8_5 r8_6 r9_4 r9_5 r10_4 r10_6 r11_4 r12_5 r12_6 r13_5 r14_6 r15_10 r16_10 r17_10
  have contra : 16000 * π ≤ (50220 : ℝ) := by
    linarith only [e0,e4,e5,e6,e10,r0_0,r1_0,r2_0,r3_4,r4_5,r5_4,r5_5,r6_6,r7_4,r7_6,r8_5,r8_6,r9_4,r9_5,r10_4,r10_6,r11_4,r12_5,r12_6,r13_5,r14_6,r15_10,r16_10,r17_10]
  linarith only [contra,Real.pi_gt_d2]

theorem exclude (p : Configuration 11) (h : Registered.Cell 259 p) : False := by
  obtain ⟨t, ht, σ, hp⟩ := h
  have eq : t = 259 := by
    apply Fin.ext
    first | exact ht | exact ht.symm
  subst t
  rw [show faces 259 = fs259 by decide +kernel] at hp
  exact belt _ hp
end Thomson.Graph18.Belt
#print axioms Thomson.Graph18.Belt.exclude
