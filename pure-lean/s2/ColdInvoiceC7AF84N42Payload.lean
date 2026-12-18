import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF84N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v84 : Nat := laneScratch% 2443813783553
def v85 : Nat := laneScratch% 2443813783554
def v86 : Nat := laneScratch% 2443813783555
def v87 : Nat := laneScratch% 2443813783556
def v88 : Nat := laneScratch% 2443813783557
def v89 : Nat := laneScratch% 2443813783558
def v90 : Nat := laneScratch% 2443813783559
def v91 : Nat := laneScratch% 2443813783560
def v92 : Nat := laneScratch% 2443813783561
def v93 : Nat := laneScratch% 2443813783562
def v94 : Nat := laneScratch% 2443813783563
def v95 : Nat := laneScratch% 2443813783564
def v96 : Nat := laneScratch% 2443813783565
def v97 : Nat := laneScratch% 2443813783566
def v98 : Nat := laneScratch% 2443813783567
def v99 : Nat := laneScratch% 2443813783568
def v100 : Nat := laneScratch% 2443813783569
def v101 : Nat := laneScratch% 2443813783570
def v102 : Nat := laneScratch% 2443813783571
def v103 : Nat := laneScratch% 2443813783572
def v104 : Nat := laneScratch% 2443813783573
def v105 : Nat := laneScratch% 2443813783574
def v106 : Nat := laneScratch% 2443813783575
def v107 : Nat := laneScratch% 2443813783576
def v108 : Nat := laneScratch% 2443813783577
def v109 : Nat := laneScratch% 2443813783578
def v110 : Nat := laneScratch% 2443813783579
def v111 : Nat := laneScratch% 2443813783580
def v112 : Nat := laneScratch% 2443813783581
def v113 : Nat := laneScratch% 2443813783582
def v114 : Nat := laneScratch% 2443813783583
def v115 : Nat := laneScratch% 2443813783584
def v116 : Nat := laneScratch% 2443813783585
def v117 : Nat := laneScratch% 2443813783586
def v118 : Nat := laneScratch% 2443813783587
def v119 : Nat := laneScratch% 2443813783588
def v120 : Nat := laneScratch% 2443813783589
def v121 : Nat := laneScratch% 2443813783590
def v122 : Nat := laneScratch% 2443813783591
def v123 : Nat := laneScratch% 2443813783592
def v124 : Nat := laneScratch% 2443813783593
def v125 : Nat := laneScratch% 2443813783594
def r : Triple := ⟨(Int.ofNat (laneScratch% 2443813783595)),(Int.ofNat (laneScratch% 2443813783596)),(Int.ofNat (laneScratch% 2443813783597))⟩
def cols : List Nat := [v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF84N42
