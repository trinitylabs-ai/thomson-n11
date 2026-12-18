import PairModelRouteLiteDeck
import PairModelRouteReady6Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7GF42N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v42 : Nat := laneScratch% 2580900372481
def v43 : Nat := laneScratch% 2580900372482
def v44 : Nat := laneScratch% 2580900372483
def v45 : Nat := laneScratch% 2580900372484
def v46 : Nat := laneScratch% 2580900372485
def v47 : Nat := laneScratch% 2580900372486
def v48 : Nat := laneScratch% 2580900372487
def v49 : Nat := laneScratch% 2580900372488
def v50 : Nat := laneScratch% 2580900372489
def v51 : Nat := laneScratch% 2580900372490
def v52 : Nat := laneScratch% 2580900372491
def v53 : Nat := laneScratch% 2580900372492
def v54 : Nat := laneScratch% 2580900372493
def v55 : Nat := laneScratch% 2580900372494
def v56 : Nat := laneScratch% 2580900372495
def v57 : Nat := laneScratch% 2580900372496
def v58 : Nat := laneScratch% 2580900372497
def v59 : Nat := laneScratch% 2580900372498
def v60 : Nat := laneScratch% 2580900372499
def v61 : Nat := laneScratch% 2580900372500
def v62 : Nat := laneScratch% 2580900372501
def v63 : Nat := laneScratch% 2580900372502
def v64 : Nat := laneScratch% 2580900372503
def v65 : Nat := laneScratch% 2580900372504
def v66 : Nat := laneScratch% 2580900372505
def v67 : Nat := laneScratch% 2580900372506
def v68 : Nat := laneScratch% 2580900372507
def v69 : Nat := laneScratch% 2580900372508
def v70 : Nat := laneScratch% 2580900372509
def v71 : Nat := laneScratch% 2580900372510
def v72 : Nat := laneScratch% 2580900372511
def v73 : Nat := laneScratch% 2580900372512
def v74 : Nat := laneScratch% 2580900372513
def v75 : Nat := laneScratch% 2580900372514
def v76 : Nat := laneScratch% 2580900372515
def v77 : Nat := laneScratch% 2580900372516
def v78 : Nat := laneScratch% 2580900372517
def v79 : Nat := laneScratch% 2580900372518
def v80 : Nat := laneScratch% 2580900372519
def v81 : Nat := laneScratch% 2580900372520
def v82 : Nat := laneScratch% 2580900372521
def v83 : Nat := laneScratch% 2580900372522
def r : Triple := ⟨(Int.ofNat (laneScratch% 2580900372523)),(Int.ofNat (laneScratch% 2580900372524)),(Int.ofNat (laneScratch% 2580900372525))⟩
def cols : List Nat := [v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D6.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7GF42N42
