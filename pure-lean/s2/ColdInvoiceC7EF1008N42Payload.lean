import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1008N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1008 : Nat := laneScratch% 2520285280257
def v1009 : Nat := laneScratch% 2520285280258
def v1010 : Nat := laneScratch% 2520285280259
def v1011 : Nat := laneScratch% 2520285280260
def v1012 : Nat := laneScratch% 2520285280261
def v1013 : Nat := laneScratch% 2520285280262
def v1014 : Nat := laneScratch% 2520285280263
def v1015 : Nat := laneScratch% 2520285280264
def v1016 : Nat := laneScratch% 2520285280265
def v1017 : Nat := laneScratch% 2520285280266
def v1018 : Nat := laneScratch% 2520285280267
def v1019 : Nat := laneScratch% 2520285280268
def v1020 : Nat := laneScratch% 2520285280269
def v1021 : Nat := laneScratch% 2520285280270
def v1022 : Nat := laneScratch% 2520285280271
def v1023 : Nat := laneScratch% 2520285280272
def v1024 : Nat := laneScratch% 2520285280273
def v1025 : Nat := laneScratch% 2520285280274
def v1026 : Nat := laneScratch% 2520285280275
def v1027 : Nat := laneScratch% 2520285280276
def v1028 : Nat := laneScratch% 2520285280277
def v1029 : Nat := laneScratch% 2520285280278
def v1030 : Nat := laneScratch% 2520285280279
def v1031 : Nat := laneScratch% 2520285280280
def v1032 : Nat := laneScratch% 2520285280281
def v1033 : Nat := laneScratch% 2520285280282
def v1034 : Nat := laneScratch% 2520285280283
def v1035 : Nat := laneScratch% 2520285280284
def v1036 : Nat := laneScratch% 2520285280285
def v1037 : Nat := laneScratch% 2520285280286
def v1038 : Nat := laneScratch% 2520285280287
def v1039 : Nat := laneScratch% 2520285280288
def v1040 : Nat := laneScratch% 2520285280289
def v1041 : Nat := laneScratch% 2520285280290
def v1042 : Nat := laneScratch% 2520285280291
def v1043 : Nat := laneScratch% 2520285280292
def v1044 : Nat := laneScratch% 2520285280293
def v1045 : Nat := laneScratch% 2520285280294
def v1046 : Nat := laneScratch% 2520285280295
def v1047 : Nat := laneScratch% 2520285280296
def v1048 : Nat := laneScratch% 2520285280297
def v1049 : Nat := laneScratch% 2520285280298
def r : Triple := ⟨(Int.ofNat (laneScratch% 2520285280299)),(Int.ofNat (laneScratch% 2520285280300)),(Int.ofNat (laneScratch% 2520285280301))⟩
def cols : List Nat := [v1008,v1009,v1010,v1011,v1012,v1013,v1014,v1015,v1016,v1017,v1018,v1019,v1020,v1021,v1022,v1023,v1024,v1025,v1026,v1027,v1028,v1029,v1030,v1031,v1032,v1033,v1034,v1035,v1036,v1037,v1038,v1039,v1040,v1041,v1042,v1043,v1044,v1045,v1046,v1047,v1048,v1049]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1008N42
