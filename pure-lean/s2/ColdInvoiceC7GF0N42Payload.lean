import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF0N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v0 : Nat := laneScratch% 2580548007937
def v1 : Nat := laneScratch% 2580548007938
def v2 : Nat := laneScratch% 2580548007939
def v3 : Nat := laneScratch% 2580548007940
def v4 : Nat := laneScratch% 2580548007941
def v5 : Nat := laneScratch% 2580548007942
def v6 : Nat := laneScratch% 2580548007943
def v7 : Nat := laneScratch% 2580548007944
def v8 : Nat := laneScratch% 2580548007945
def v9 : Nat := laneScratch% 2580548007946
def v10 : Nat := laneScratch% 2580548007947
def v11 : Nat := laneScratch% 2580548007948
def v12 : Nat := laneScratch% 2580548007949
def v13 : Nat := laneScratch% 2580548007950
def v14 : Nat := laneScratch% 2580548007951
def v15 : Nat := laneScratch% 2580548007952
def v16 : Nat := laneScratch% 2580548007953
def v17 : Nat := laneScratch% 2580548007954
def v18 : Nat := laneScratch% 2580548007955
def v19 : Nat := laneScratch% 2580548007956
def v20 : Nat := laneScratch% 2580548007957
def v21 : Nat := laneScratch% 2580548007958
def v22 : Nat := laneScratch% 2580548007959
def v23 : Nat := laneScratch% 2580548007960
def v24 : Nat := laneScratch% 2580548007961
def v25 : Nat := laneScratch% 2580548007962
def v26 : Nat := laneScratch% 2580548007963
def v27 : Nat := laneScratch% 2580548007964
def v28 : Nat := laneScratch% 2580548007965
def v29 : Nat := laneScratch% 2580548007966
def v30 : Nat := laneScratch% 2580548007967
def v31 : Nat := laneScratch% 2580548007968
def v32 : Nat := laneScratch% 2580548007969
def v33 : Nat := laneScratch% 2580548007970
def v34 : Nat := laneScratch% 2580548007971
def v35 : Nat := laneScratch% 2580548007972
def v36 : Nat := laneScratch% 2580548007973
def v37 : Nat := laneScratch% 2580548007974
def v38 : Nat := laneScratch% 2580548007975
def v39 : Nat := laneScratch% 2580548007976
def v40 : Nat := laneScratch% 2580548007977
def v41 : Nat := laneScratch% 2580548007978
def r : Triple := ⟨(Int.ofNat (laneScratch% 2580548007979)),(Int.ofNat (laneScratch% 2580548007980)),(Int.ofNat (laneScratch% 2580548007981))⟩
def cols : List Nat := [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF0N42
