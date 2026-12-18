import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF0N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v0 : Nat := laneScratch% 2511828531201
def v1 : Nat := laneScratch% 2511828531202
def v2 : Nat := laneScratch% 2511828531203
def v3 : Nat := laneScratch% 2511828531204
def v4 : Nat := laneScratch% 2511828531205
def v5 : Nat := laneScratch% 2511828531206
def v6 : Nat := laneScratch% 2511828531207
def v7 : Nat := laneScratch% 2511828531208
def v8 : Nat := laneScratch% 2511828531209
def v9 : Nat := laneScratch% 2511828531210
def v10 : Nat := laneScratch% 2511828531211
def v11 : Nat := laneScratch% 2511828531212
def v12 : Nat := laneScratch% 2511828531213
def v13 : Nat := laneScratch% 2511828531214
def v14 : Nat := laneScratch% 2511828531215
def v15 : Nat := laneScratch% 2511828531216
def v16 : Nat := laneScratch% 2511828531217
def v17 : Nat := laneScratch% 2511828531218
def v18 : Nat := laneScratch% 2511828531219
def v19 : Nat := laneScratch% 2511828531220
def v20 : Nat := laneScratch% 2511828531221
def v21 : Nat := laneScratch% 2511828531222
def v22 : Nat := laneScratch% 2511828531223
def v23 : Nat := laneScratch% 2511828531224
def v24 : Nat := laneScratch% 2511828531225
def v25 : Nat := laneScratch% 2511828531226
def v26 : Nat := laneScratch% 2511828531227
def v27 : Nat := laneScratch% 2511828531228
def v28 : Nat := laneScratch% 2511828531229
def v29 : Nat := laneScratch% 2511828531230
def v30 : Nat := laneScratch% 2511828531231
def v31 : Nat := laneScratch% 2511828531232
def v32 : Nat := laneScratch% 2511828531233
def v33 : Nat := laneScratch% 2511828531234
def v34 : Nat := laneScratch% 2511828531235
def v35 : Nat := laneScratch% 2511828531236
def v36 : Nat := laneScratch% 2511828531237
def v37 : Nat := laneScratch% 2511828531238
def v38 : Nat := laneScratch% 2511828531239
def v39 : Nat := laneScratch% 2511828531240
def v40 : Nat := laneScratch% 2511828531241
def v41 : Nat := laneScratch% 2511828531242
def r : Triple := ⟨(Int.ofNat (laneScratch% 2511828531243)),(Int.ofNat (laneScratch% 2511828531244)),(Int.ofNat (laneScratch% 2511828531245))⟩
def cols : List Nat := [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF0N42
