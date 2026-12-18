import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF1134N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1134 : Nat := laneScratch% 2521342373889
def v1135 : Nat := laneScratch% 2521342373890
def v1136 : Nat := laneScratch% 2521342373891
def v1137 : Nat := laneScratch% 2521342373892
def v1138 : Nat := laneScratch% 2521342373893
def v1139 : Nat := laneScratch% 2521342373894
def v1140 : Nat := laneScratch% 2521342373895
def v1141 : Nat := laneScratch% 2521342373896
def v1142 : Nat := laneScratch% 2521342373897
def v1143 : Nat := laneScratch% 2521342373898
def v1144 : Nat := laneScratch% 2521342373899
def v1145 : Nat := laneScratch% 2521342373900
def v1146 : Nat := laneScratch% 2521342373901
def v1147 : Nat := laneScratch% 2521342373902
def v1148 : Nat := laneScratch% 2521342373903
def v1149 : Nat := laneScratch% 2521342373904
def v1150 : Nat := laneScratch% 2521342373905
def v1151 : Nat := laneScratch% 2521342373906
def v1152 : Nat := laneScratch% 2521342373907
def v1153 : Nat := laneScratch% 2521342373908
def v1154 : Nat := laneScratch% 2521342373909
def v1155 : Nat := laneScratch% 2521342373910
def v1156 : Nat := laneScratch% 2521342373911
def v1157 : Nat := laneScratch% 2521342373912
def v1158 : Nat := laneScratch% 2521342373913
def v1159 : Nat := laneScratch% 2521342373914
def v1160 : Nat := laneScratch% 2521342373915
def v1161 : Nat := laneScratch% 2521342373916
def v1162 : Nat := laneScratch% 2521342373917
def v1163 : Nat := laneScratch% 2521342373918
def v1164 : Nat := laneScratch% 2521342373919
def v1165 : Nat := laneScratch% 2521342373920
def v1166 : Nat := laneScratch% 2521342373921
def v1167 : Nat := laneScratch% 2521342373922
def v1168 : Nat := laneScratch% 2521342373923
def v1169 : Nat := laneScratch% 2521342373924
def v1170 : Nat := laneScratch% 2521342373925
def v1171 : Nat := laneScratch% 2521342373926
def v1172 : Nat := laneScratch% 2521342373927
def v1173 : Nat := laneScratch% 2521342373928
def v1174 : Nat := laneScratch% 2521342373929
def v1175 : Nat := laneScratch% 2521342373930
def r : Triple := ⟨(Int.ofNat (laneScratch% 2521342373931)),(Int.ofNat (laneScratch% 2521342373932)),(Int.ofNat (laneScratch% 2521342373933))⟩
def cols : List Nat := [v1134,v1135,v1136,v1137,v1138,v1139,v1140,v1141,v1142,v1143,v1144,v1145,v1146,v1147,v1148,v1149,v1150,v1151,v1152,v1153,v1154,v1155,v1156,v1157,v1158,v1159,v1160,v1161,v1162,v1163,v1164,v1165,v1166,v1167,v1168,v1169,v1170,v1171,v1172,v1173,v1174,v1175]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF1134N42
