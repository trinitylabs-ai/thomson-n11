import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1218N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1218 : Nat := laneScratch% 2522047102977
def v1219 : Nat := laneScratch% 2522047102978
def v1220 : Nat := laneScratch% 2522047102979
def v1221 : Nat := laneScratch% 2522047102980
def v1222 : Nat := laneScratch% 2522047102981
def v1223 : Nat := laneScratch% 2522047102982
def v1224 : Nat := laneScratch% 2522047102983
def v1225 : Nat := laneScratch% 2522047102984
def v1226 : Nat := laneScratch% 2522047102985
def v1227 : Nat := laneScratch% 2522047102986
def v1228 : Nat := laneScratch% 2522047102987
def v1229 : Nat := laneScratch% 2522047102988
def v1230 : Nat := laneScratch% 2522047102989
def v1231 : Nat := laneScratch% 2522047102990
def v1232 : Nat := laneScratch% 2522047102991
def v1233 : Nat := laneScratch% 2522047102992
def v1234 : Nat := laneScratch% 2522047102993
def v1235 : Nat := laneScratch% 2522047102994
def v1236 : Nat := laneScratch% 2522047102995
def v1237 : Nat := laneScratch% 2522047102996
def v1238 : Nat := laneScratch% 2522047102997
def v1239 : Nat := laneScratch% 2522047102998
def v1240 : Nat := laneScratch% 2522047102999
def v1241 : Nat := laneScratch% 2522047103000
def v1242 : Nat := laneScratch% 2522047103001
def v1243 : Nat := laneScratch% 2522047103002
def v1244 : Nat := laneScratch% 2522047103003
def v1245 : Nat := laneScratch% 2522047103004
def v1246 : Nat := laneScratch% 2522047103005
def v1247 : Nat := laneScratch% 2522047103006
def v1248 : Nat := laneScratch% 2522047103007
def v1249 : Nat := laneScratch% 2522047103008
def v1250 : Nat := laneScratch% 2522047103009
def v1251 : Nat := laneScratch% 2522047103010
def v1252 : Nat := laneScratch% 2522047103011
def v1253 : Nat := laneScratch% 2522047103012
def v1254 : Nat := laneScratch% 2522047103013
def v1255 : Nat := laneScratch% 2522047103014
def v1256 : Nat := laneScratch% 2522047103015
def v1257 : Nat := laneScratch% 2522047103016
def v1258 : Nat := laneScratch% 2522047103017
def v1259 : Nat := laneScratch% 2522047103018
def r : Triple := ⟨(Int.ofNat (laneScratch% 2522047103019)),(Int.ofNat (laneScratch% 2522047103020)),(Int.ofNat (laneScratch% 2522047103021))⟩
def cols : List Nat := [v1218,v1219,v1220,v1221,v1222,v1223,v1224,v1225,v1226,v1227,v1228,v1229,v1230,v1231,v1232,v1233,v1234,v1235,v1236,v1237,v1238,v1239,v1240,v1241,v1242,v1243,v1244,v1245,v1246,v1247,v1248,v1249,v1250,v1251,v1252,v1253,v1254,v1255,v1256,v1257,v1258,v1259]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1218N42
