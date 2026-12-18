import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1218N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1218 : Nat := laneScratch% 2453327626241
def v1219 : Nat := laneScratch% 2453327626242
def v1220 : Nat := laneScratch% 2453327626243
def v1221 : Nat := laneScratch% 2453327626244
def v1222 : Nat := laneScratch% 2453327626245
def v1223 : Nat := laneScratch% 2453327626246
def v1224 : Nat := laneScratch% 2453327626247
def v1225 : Nat := laneScratch% 2453327626248
def v1226 : Nat := laneScratch% 2453327626249
def v1227 : Nat := laneScratch% 2453327626250
def v1228 : Nat := laneScratch% 2453327626251
def v1229 : Nat := laneScratch% 2453327626252
def v1230 : Nat := laneScratch% 2453327626253
def v1231 : Nat := laneScratch% 2453327626254
def v1232 : Nat := laneScratch% 2453327626255
def v1233 : Nat := laneScratch% 2453327626256
def v1234 : Nat := laneScratch% 2453327626257
def v1235 : Nat := laneScratch% 2453327626258
def v1236 : Nat := laneScratch% 2453327626259
def v1237 : Nat := laneScratch% 2453327626260
def v1238 : Nat := laneScratch% 2453327626261
def v1239 : Nat := laneScratch% 2453327626262
def v1240 : Nat := laneScratch% 2453327626263
def v1241 : Nat := laneScratch% 2453327626264
def v1242 : Nat := laneScratch% 2453327626265
def v1243 : Nat := laneScratch% 2453327626266
def v1244 : Nat := laneScratch% 2453327626267
def v1245 : Nat := laneScratch% 2453327626268
def v1246 : Nat := laneScratch% 2453327626269
def v1247 : Nat := laneScratch% 2453327626270
def v1248 : Nat := laneScratch% 2453327626271
def v1249 : Nat := laneScratch% 2453327626272
def v1250 : Nat := laneScratch% 2453327626273
def v1251 : Nat := laneScratch% 2453327626274
def v1252 : Nat := laneScratch% 2453327626275
def v1253 : Nat := laneScratch% 2453327626276
def v1254 : Nat := laneScratch% 2453327626277
def v1255 : Nat := laneScratch% 2453327626278
def v1256 : Nat := laneScratch% 2453327626279
def v1257 : Nat := laneScratch% 2453327626280
def v1258 : Nat := laneScratch% 2453327626281
def v1259 : Nat := laneScratch% 2453327626282
def r : Triple := ⟨(Int.ofNat (laneScratch% 2453327626283)),(Int.ofNat (laneScratch% 2453327626284)),(Int.ofNat (laneScratch% 2453327626285))⟩
def cols : List Nat := [v1218,v1219,v1220,v1221,v1222,v1223,v1224,v1225,v1226,v1227,v1228,v1229,v1230,v1231,v1232,v1233,v1234,v1235,v1236,v1237,v1238,v1239,v1240,v1241,v1242,v1243,v1244,v1245,v1246,v1247,v1248,v1249,v1250,v1251,v1252,v1253,v1254,v1255,v1256,v1257,v1258,v1259]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1218N42
