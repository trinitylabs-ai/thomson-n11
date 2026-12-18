import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1092N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1092 : Nat := laneScratch% 2520990009345
def v1093 : Nat := laneScratch% 2520990009346
def v1094 : Nat := laneScratch% 2520990009347
def v1095 : Nat := laneScratch% 2520990009348
def v1096 : Nat := laneScratch% 2520990009349
def v1097 : Nat := laneScratch% 2520990009350
def v1098 : Nat := laneScratch% 2520990009351
def v1099 : Nat := laneScratch% 2520990009352
def v1100 : Nat := laneScratch% 2520990009353
def v1101 : Nat := laneScratch% 2520990009354
def v1102 : Nat := laneScratch% 2520990009355
def v1103 : Nat := laneScratch% 2520990009356
def v1104 : Nat := laneScratch% 2520990009357
def v1105 : Nat := laneScratch% 2520990009358
def v1106 : Nat := laneScratch% 2520990009359
def v1107 : Nat := laneScratch% 2520990009360
def v1108 : Nat := laneScratch% 2520990009361
def v1109 : Nat := laneScratch% 2520990009362
def v1110 : Nat := laneScratch% 2520990009363
def v1111 : Nat := laneScratch% 2520990009364
def v1112 : Nat := laneScratch% 2520990009365
def v1113 : Nat := laneScratch% 2520990009366
def v1114 : Nat := laneScratch% 2520990009367
def v1115 : Nat := laneScratch% 2520990009368
def v1116 : Nat := laneScratch% 2520990009369
def v1117 : Nat := laneScratch% 2520990009370
def v1118 : Nat := laneScratch% 2520990009371
def v1119 : Nat := laneScratch% 2520990009372
def v1120 : Nat := laneScratch% 2520990009373
def v1121 : Nat := laneScratch% 2520990009374
def v1122 : Nat := laneScratch% 2520990009375
def v1123 : Nat := laneScratch% 2520990009376
def v1124 : Nat := laneScratch% 2520990009377
def v1125 : Nat := laneScratch% 2520990009378
def v1126 : Nat := laneScratch% 2520990009379
def v1127 : Nat := laneScratch% 2520990009380
def v1128 : Nat := laneScratch% 2520990009381
def v1129 : Nat := laneScratch% 2520990009382
def v1130 : Nat := laneScratch% 2520990009383
def v1131 : Nat := laneScratch% 2520990009384
def v1132 : Nat := laneScratch% 2520990009385
def v1133 : Nat := laneScratch% 2520990009386
def r : Triple := ⟨(Int.ofNat (laneScratch% 2520990009387)),(Int.ofNat (laneScratch% 2520990009388)),(Int.ofNat (laneScratch% 2520990009389))⟩
def cols : List Nat := [v1092,v1093,v1094,v1095,v1096,v1097,v1098,v1099,v1100,v1101,v1102,v1103,v1104,v1105,v1106,v1107,v1108,v1109,v1110,v1111,v1112,v1113,v1114,v1115,v1116,v1117,v1118,v1119,v1120,v1121,v1122,v1123,v1124,v1125,v1126,v1127,v1128,v1129,v1130,v1131,v1132,v1133]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1092N42
