import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF84N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v84 : Nat := laneScratch% 2512533260289
def v85 : Nat := laneScratch% 2512533260290
def v86 : Nat := laneScratch% 2512533260291
def v87 : Nat := laneScratch% 2512533260292
def v88 : Nat := laneScratch% 2512533260293
def v89 : Nat := laneScratch% 2512533260294
def v90 : Nat := laneScratch% 2512533260295
def v91 : Nat := laneScratch% 2512533260296
def v92 : Nat := laneScratch% 2512533260297
def v93 : Nat := laneScratch% 2512533260298
def v94 : Nat := laneScratch% 2512533260299
def v95 : Nat := laneScratch% 2512533260300
def v96 : Nat := laneScratch% 2512533260301
def v97 : Nat := laneScratch% 2512533260302
def v98 : Nat := laneScratch% 2512533260303
def v99 : Nat := laneScratch% 2512533260304
def v100 : Nat := laneScratch% 2512533260305
def v101 : Nat := laneScratch% 2512533260306
def v102 : Nat := laneScratch% 2512533260307
def v103 : Nat := laneScratch% 2512533260308
def v104 : Nat := laneScratch% 2512533260309
def v105 : Nat := laneScratch% 2512533260310
def v106 : Nat := laneScratch% 2512533260311
def v107 : Nat := laneScratch% 2512533260312
def v108 : Nat := laneScratch% 2512533260313
def v109 : Nat := laneScratch% 2512533260314
def v110 : Nat := laneScratch% 2512533260315
def v111 : Nat := laneScratch% 2512533260316
def v112 : Nat := laneScratch% 2512533260317
def v113 : Nat := laneScratch% 2512533260318
def v114 : Nat := laneScratch% 2512533260319
def v115 : Nat := laneScratch% 2512533260320
def v116 : Nat := laneScratch% 2512533260321
def v117 : Nat := laneScratch% 2512533260322
def v118 : Nat := laneScratch% 2512533260323
def v119 : Nat := laneScratch% 2512533260324
def v120 : Nat := laneScratch% 2512533260325
def v121 : Nat := laneScratch% 2512533260326
def v122 : Nat := laneScratch% 2512533260327
def v123 : Nat := laneScratch% 2512533260328
def v124 : Nat := laneScratch% 2512533260329
def v125 : Nat := laneScratch% 2512533260330
def r : Triple := ⟨(Int.ofNat (laneScratch% 2512533260331)),(Int.ofNat (laneScratch% 2512533260332)),(Int.ofNat (laneScratch% 2512533260333))⟩
def cols : List Nat := [v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF84N42
