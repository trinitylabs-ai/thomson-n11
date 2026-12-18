import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF42N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v42 : Nat := laneScratch% 2512180895745
def v43 : Nat := laneScratch% 2512180895746
def v44 : Nat := laneScratch% 2512180895747
def v45 : Nat := laneScratch% 2512180895748
def v46 : Nat := laneScratch% 2512180895749
def v47 : Nat := laneScratch% 2512180895750
def v48 : Nat := laneScratch% 2512180895751
def v49 : Nat := laneScratch% 2512180895752
def v50 : Nat := laneScratch% 2512180895753
def v51 : Nat := laneScratch% 2512180895754
def v52 : Nat := laneScratch% 2512180895755
def v53 : Nat := laneScratch% 2512180895756
def v54 : Nat := laneScratch% 2512180895757
def v55 : Nat := laneScratch% 2512180895758
def v56 : Nat := laneScratch% 2512180895759
def v57 : Nat := laneScratch% 2512180895760
def v58 : Nat := laneScratch% 2512180895761
def v59 : Nat := laneScratch% 2512180895762
def v60 : Nat := laneScratch% 2512180895763
def v61 : Nat := laneScratch% 2512180895764
def v62 : Nat := laneScratch% 2512180895765
def v63 : Nat := laneScratch% 2512180895766
def v64 : Nat := laneScratch% 2512180895767
def v65 : Nat := laneScratch% 2512180895768
def v66 : Nat := laneScratch% 2512180895769
def v67 : Nat := laneScratch% 2512180895770
def v68 : Nat := laneScratch% 2512180895771
def v69 : Nat := laneScratch% 2512180895772
def v70 : Nat := laneScratch% 2512180895773
def v71 : Nat := laneScratch% 2512180895774
def v72 : Nat := laneScratch% 2512180895775
def v73 : Nat := laneScratch% 2512180895776
def v74 : Nat := laneScratch% 2512180895777
def v75 : Nat := laneScratch% 2512180895778
def v76 : Nat := laneScratch% 2512180895779
def v77 : Nat := laneScratch% 2512180895780
def v78 : Nat := laneScratch% 2512180895781
def v79 : Nat := laneScratch% 2512180895782
def v80 : Nat := laneScratch% 2512180895783
def v81 : Nat := laneScratch% 2512180895784
def v82 : Nat := laneScratch% 2512180895785
def v83 : Nat := laneScratch% 2512180895786
def r : Triple := ⟨(Int.ofNat (laneScratch% 2512180895787)),(Int.ofNat (laneScratch% 2512180895788)),(Int.ofNat (laneScratch% 2512180895789))⟩
def cols : List Nat := [v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF42N42
