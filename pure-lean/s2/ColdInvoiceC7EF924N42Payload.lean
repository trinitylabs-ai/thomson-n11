import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF924N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v924 : Nat := laneScratch% 2519580551169
def v925 : Nat := laneScratch% 2519580551170
def v926 : Nat := laneScratch% 2519580551171
def v927 : Nat := laneScratch% 2519580551172
def v928 : Nat := laneScratch% 2519580551173
def v929 : Nat := laneScratch% 2519580551174
def v930 : Nat := laneScratch% 2519580551175
def v931 : Nat := laneScratch% 2519580551176
def v932 : Nat := laneScratch% 2519580551177
def v933 : Nat := laneScratch% 2519580551178
def v934 : Nat := laneScratch% 2519580551179
def v935 : Nat := laneScratch% 2519580551180
def v936 : Nat := laneScratch% 2519580551181
def v937 : Nat := laneScratch% 2519580551182
def v938 : Nat := laneScratch% 2519580551183
def v939 : Nat := laneScratch% 2519580551184
def v940 : Nat := laneScratch% 2519580551185
def v941 : Nat := laneScratch% 2519580551186
def v942 : Nat := laneScratch% 2519580551187
def v943 : Nat := laneScratch% 2519580551188
def v944 : Nat := laneScratch% 2519580551189
def v945 : Nat := laneScratch% 2519580551190
def v946 : Nat := laneScratch% 2519580551191
def v947 : Nat := laneScratch% 2519580551192
def v948 : Nat := laneScratch% 2519580551193
def v949 : Nat := laneScratch% 2519580551194
def v950 : Nat := laneScratch% 2519580551195
def v951 : Nat := laneScratch% 2519580551196
def v952 : Nat := laneScratch% 2519580551197
def v953 : Nat := laneScratch% 2519580551198
def v954 : Nat := laneScratch% 2519580551199
def v955 : Nat := laneScratch% 2519580551200
def v956 : Nat := laneScratch% 2519580551201
def v957 : Nat := laneScratch% 2519580551202
def v958 : Nat := laneScratch% 2519580551203
def v959 : Nat := laneScratch% 2519580551204
def v960 : Nat := laneScratch% 2519580551205
def v961 : Nat := laneScratch% 2519580551206
def v962 : Nat := laneScratch% 2519580551207
def v963 : Nat := laneScratch% 2519580551208
def v964 : Nat := laneScratch% 2519580551209
def v965 : Nat := laneScratch% 2519580551210
def r : Triple := ⟨(Int.ofNat (laneScratch% 2519580551211)),(Int.ofNat (laneScratch% 2519580551212)),(Int.ofNat (laneScratch% 2519580551213))⟩
def cols : List Nat := [v924,v925,v926,v927,v928,v929,v930,v931,v932,v933,v934,v935,v936,v937,v938,v939,v940,v941,v942,v943,v944,v945,v946,v947,v948,v949,v950,v951,v952,v953,v954,v955,v956,v957,v958,v959,v960,v961,v962,v963,v964,v965]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF924N42
