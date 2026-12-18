import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF42N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v42 : Nat := laneScratch% 2443461419009
def v43 : Nat := laneScratch% 2443461419010
def v44 : Nat := laneScratch% 2443461419011
def v45 : Nat := laneScratch% 2443461419012
def v46 : Nat := laneScratch% 2443461419013
def v47 : Nat := laneScratch% 2443461419014
def v48 : Nat := laneScratch% 2443461419015
def v49 : Nat := laneScratch% 2443461419016
def v50 : Nat := laneScratch% 2443461419017
def v51 : Nat := laneScratch% 2443461419018
def v52 : Nat := laneScratch% 2443461419019
def v53 : Nat := laneScratch% 2443461419020
def v54 : Nat := laneScratch% 2443461419021
def v55 : Nat := laneScratch% 2443461419022
def v56 : Nat := laneScratch% 2443461419023
def v57 : Nat := laneScratch% 2443461419024
def v58 : Nat := laneScratch% 2443461419025
def v59 : Nat := laneScratch% 2443461419026
def v60 : Nat := laneScratch% 2443461419027
def v61 : Nat := laneScratch% 2443461419028
def v62 : Nat := laneScratch% 2443461419029
def v63 : Nat := laneScratch% 2443461419030
def v64 : Nat := laneScratch% 2443461419031
def v65 : Nat := laneScratch% 2443461419032
def v66 : Nat := laneScratch% 2443461419033
def v67 : Nat := laneScratch% 2443461419034
def v68 : Nat := laneScratch% 2443461419035
def v69 : Nat := laneScratch% 2443461419036
def v70 : Nat := laneScratch% 2443461419037
def v71 : Nat := laneScratch% 2443461419038
def v72 : Nat := laneScratch% 2443461419039
def v73 : Nat := laneScratch% 2443461419040
def v74 : Nat := laneScratch% 2443461419041
def v75 : Nat := laneScratch% 2443461419042
def v76 : Nat := laneScratch% 2443461419043
def v77 : Nat := laneScratch% 2443461419044
def v78 : Nat := laneScratch% 2443461419045
def v79 : Nat := laneScratch% 2443461419046
def v80 : Nat := laneScratch% 2443461419047
def v81 : Nat := laneScratch% 2443461419048
def v82 : Nat := laneScratch% 2443461419049
def v83 : Nat := laneScratch% 2443461419050
def r : Triple := ⟨(Int.ofNat (laneScratch% 2443461419051)),(Int.ofNat (laneScratch% 2443461419052)),(Int.ofNat (laneScratch% 2443461419053))⟩
def cols : List Nat := [v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF42N42
