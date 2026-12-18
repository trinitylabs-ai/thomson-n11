import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF1134N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v1134 : Nat := laneScratch% 2452622897153
def v1135 : Nat := laneScratch% 2452622897154
def v1136 : Nat := laneScratch% 2452622897155
def v1137 : Nat := laneScratch% 2452622897156
def v1138 : Nat := laneScratch% 2452622897157
def v1139 : Nat := laneScratch% 2452622897158
def v1140 : Nat := laneScratch% 2452622897159
def v1141 : Nat := laneScratch% 2452622897160
def v1142 : Nat := laneScratch% 2452622897161
def v1143 : Nat := laneScratch% 2452622897162
def v1144 : Nat := laneScratch% 2452622897163
def v1145 : Nat := laneScratch% 2452622897164
def v1146 : Nat := laneScratch% 2452622897165
def v1147 : Nat := laneScratch% 2452622897166
def v1148 : Nat := laneScratch% 2452622897167
def v1149 : Nat := laneScratch% 2452622897168
def v1150 : Nat := laneScratch% 2452622897169
def v1151 : Nat := laneScratch% 2452622897170
def v1152 : Nat := laneScratch% 2452622897171
def v1153 : Nat := laneScratch% 2452622897172
def v1154 : Nat := laneScratch% 2452622897173
def v1155 : Nat := laneScratch% 2452622897174
def v1156 : Nat := laneScratch% 2452622897175
def v1157 : Nat := laneScratch% 2452622897176
def v1158 : Nat := laneScratch% 2452622897177
def v1159 : Nat := laneScratch% 2452622897178
def v1160 : Nat := laneScratch% 2452622897179
def v1161 : Nat := laneScratch% 2452622897180
def v1162 : Nat := laneScratch% 2452622897181
def v1163 : Nat := laneScratch% 2452622897182
def v1164 : Nat := laneScratch% 2452622897183
def v1165 : Nat := laneScratch% 2452622897184
def v1166 : Nat := laneScratch% 2452622897185
def v1167 : Nat := laneScratch% 2452622897186
def v1168 : Nat := laneScratch% 2452622897187
def v1169 : Nat := laneScratch% 2452622897188
def v1170 : Nat := laneScratch% 2452622897189
def v1171 : Nat := laneScratch% 2452622897190
def v1172 : Nat := laneScratch% 2452622897191
def v1173 : Nat := laneScratch% 2452622897192
def v1174 : Nat := laneScratch% 2452622897193
def v1175 : Nat := laneScratch% 2452622897194
def r : Triple := ⟨(Int.ofNat (laneScratch% 2452622897195)),(Int.ofNat (laneScratch% 2452622897196)),(Int.ofNat (laneScratch% 2452622897197))⟩
def cols : List Nat := [v1134,v1135,v1136,v1137,v1138,v1139,v1140,v1141,v1142,v1143,v1144,v1145,v1146,v1147,v1148,v1149,v1150,v1151,v1152,v1153,v1154,v1155,v1156,v1157,v1158,v1159,v1160,v1161,v1162,v1163,v1164,v1165,v1166,v1167,v1168,v1169,v1170,v1171,v1172,v1173,v1174,v1175]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF1134N42
