import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF714N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v714 : Nat := laneScratch% 2517818728449
def v715 : Nat := laneScratch% 2517818728450
def v716 : Nat := laneScratch% 2517818728451
def v717 : Nat := laneScratch% 2517818728452
def v718 : Nat := laneScratch% 2517818728453
def v719 : Nat := laneScratch% 2517818728454
def v720 : Nat := laneScratch% 2517818728455
def v721 : Nat := laneScratch% 2517818728456
def v722 : Nat := laneScratch% 2517818728457
def v723 : Nat := laneScratch% 2517818728458
def v724 : Nat := laneScratch% 2517818728459
def v725 : Nat := laneScratch% 2517818728460
def v726 : Nat := laneScratch% 2517818728461
def v727 : Nat := laneScratch% 2517818728462
def v728 : Nat := laneScratch% 2517818728463
def v729 : Nat := laneScratch% 2517818728464
def v730 : Nat := laneScratch% 2517818728465
def v731 : Nat := laneScratch% 2517818728466
def v732 : Nat := laneScratch% 2517818728467
def v733 : Nat := laneScratch% 2517818728468
def v734 : Nat := laneScratch% 2517818728469
def v735 : Nat := laneScratch% 2517818728470
def v736 : Nat := laneScratch% 2517818728471
def v737 : Nat := laneScratch% 2517818728472
def v738 : Nat := laneScratch% 2517818728473
def v739 : Nat := laneScratch% 2517818728474
def v740 : Nat := laneScratch% 2517818728475
def v741 : Nat := laneScratch% 2517818728476
def v742 : Nat := laneScratch% 2517818728477
def v743 : Nat := laneScratch% 2517818728478
def v744 : Nat := laneScratch% 2517818728479
def v745 : Nat := laneScratch% 2517818728480
def v746 : Nat := laneScratch% 2517818728481
def v747 : Nat := laneScratch% 2517818728482
def v748 : Nat := laneScratch% 2517818728483
def v749 : Nat := laneScratch% 2517818728484
def v750 : Nat := laneScratch% 2517818728485
def v751 : Nat := laneScratch% 2517818728486
def v752 : Nat := laneScratch% 2517818728487
def v753 : Nat := laneScratch% 2517818728488
def v754 : Nat := laneScratch% 2517818728489
def v755 : Nat := laneScratch% 2517818728490
def r : Triple := ⟨(Int.ofNat (laneScratch% 2517818728491)),(Int.ofNat (laneScratch% 2517818728492)),(Int.ofNat (laneScratch% 2517818728493))⟩
def cols : List Nat := [v714,v715,v716,v717,v718,v719,v720,v721,v722,v723,v724,v725,v726,v727,v728,v729,v730,v731,v732,v733,v734,v735,v736,v737,v738,v739,v740,v741,v742,v743,v744,v745,v746,v747,v748,v749,v750,v751,v752,v753,v754,v755]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF714N42
