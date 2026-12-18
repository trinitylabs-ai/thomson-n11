import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF0N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v0 : Nat := laneScratch% 2443109054465
def v1 : Nat := laneScratch% 2443109054466
def v2 : Nat := laneScratch% 2443109054467
def v3 : Nat := laneScratch% 2443109054468
def v4 : Nat := laneScratch% 2443109054469
def v5 : Nat := laneScratch% 2443109054470
def v6 : Nat := laneScratch% 2443109054471
def v7 : Nat := laneScratch% 2443109054472
def v8 : Nat := laneScratch% 2443109054473
def v9 : Nat := laneScratch% 2443109054474
def v10 : Nat := laneScratch% 2443109054475
def v11 : Nat := laneScratch% 2443109054476
def v12 : Nat := laneScratch% 2443109054477
def v13 : Nat := laneScratch% 2443109054478
def v14 : Nat := laneScratch% 2443109054479
def v15 : Nat := laneScratch% 2443109054480
def v16 : Nat := laneScratch% 2443109054481
def v17 : Nat := laneScratch% 2443109054482
def v18 : Nat := laneScratch% 2443109054483
def v19 : Nat := laneScratch% 2443109054484
def v20 : Nat := laneScratch% 2443109054485
def v21 : Nat := laneScratch% 2443109054486
def v22 : Nat := laneScratch% 2443109054487
def v23 : Nat := laneScratch% 2443109054488
def v24 : Nat := laneScratch% 2443109054489
def v25 : Nat := laneScratch% 2443109054490
def v26 : Nat := laneScratch% 2443109054491
def v27 : Nat := laneScratch% 2443109054492
def v28 : Nat := laneScratch% 2443109054493
def v29 : Nat := laneScratch% 2443109054494
def v30 : Nat := laneScratch% 2443109054495
def v31 : Nat := laneScratch% 2443109054496
def v32 : Nat := laneScratch% 2443109054497
def v33 : Nat := laneScratch% 2443109054498
def v34 : Nat := laneScratch% 2443109054499
def v35 : Nat := laneScratch% 2443109054500
def v36 : Nat := laneScratch% 2443109054501
def v37 : Nat := laneScratch% 2443109054502
def v38 : Nat := laneScratch% 2443109054503
def v39 : Nat := laneScratch% 2443109054504
def v40 : Nat := laneScratch% 2443109054505
def v41 : Nat := laneScratch% 2443109054506
def r : Triple := ⟨(Int.ofNat (laneScratch% 2443109054507)),(Int.ofNat (laneScratch% 2443109054508)),(Int.ofNat (laneScratch% 2443109054509))⟩
def cols : List Nat := [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF0N42
