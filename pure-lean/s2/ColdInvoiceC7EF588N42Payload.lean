import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF588N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v588 : Nat := laneScratch% 2516761634817
def v589 : Nat := laneScratch% 2516761634818
def v590 : Nat := laneScratch% 2516761634819
def v591 : Nat := laneScratch% 2516761634820
def v592 : Nat := laneScratch% 2516761634821
def v593 : Nat := laneScratch% 2516761634822
def v594 : Nat := laneScratch% 2516761634823
def v595 : Nat := laneScratch% 2516761634824
def v596 : Nat := laneScratch% 2516761634825
def v597 : Nat := laneScratch% 2516761634826
def v598 : Nat := laneScratch% 2516761634827
def v599 : Nat := laneScratch% 2516761634828
def v600 : Nat := laneScratch% 2516761634829
def v601 : Nat := laneScratch% 2516761634830
def v602 : Nat := laneScratch% 2516761634831
def v603 : Nat := laneScratch% 2516761634832
def v604 : Nat := laneScratch% 2516761634833
def v605 : Nat := laneScratch% 2516761634834
def v606 : Nat := laneScratch% 2516761634835
def v607 : Nat := laneScratch% 2516761634836
def v608 : Nat := laneScratch% 2516761634837
def v609 : Nat := laneScratch% 2516761634838
def v610 : Nat := laneScratch% 2516761634839
def v611 : Nat := laneScratch% 2516761634840
def v612 : Nat := laneScratch% 2516761634841
def v613 : Nat := laneScratch% 2516761634842
def v614 : Nat := laneScratch% 2516761634843
def v615 : Nat := laneScratch% 2516761634844
def v616 : Nat := laneScratch% 2516761634845
def v617 : Nat := laneScratch% 2516761634846
def v618 : Nat := laneScratch% 2516761634847
def v619 : Nat := laneScratch% 2516761634848
def v620 : Nat := laneScratch% 2516761634849
def v621 : Nat := laneScratch% 2516761634850
def v622 : Nat := laneScratch% 2516761634851
def v623 : Nat := laneScratch% 2516761634852
def v624 : Nat := laneScratch% 2516761634853
def v625 : Nat := laneScratch% 2516761634854
def v626 : Nat := laneScratch% 2516761634855
def v627 : Nat := laneScratch% 2516761634856
def v628 : Nat := laneScratch% 2516761634857
def v629 : Nat := laneScratch% 2516761634858
def r : Triple := ⟨(Int.ofNat (laneScratch% 2516761634859)),(Int.ofNat (laneScratch% 2516761634860)),(Int.ofNat (laneScratch% 2516761634861))⟩
def cols : List Nat := [v588,v589,v590,v591,v592,v593,v594,v595,v596,v597,v598,v599,v600,v601,v602,v603,v604,v605,v606,v607,v608,v609,v610,v611,v612,v613,v614,v615,v616,v617,v618,v619,v620,v621,v622,v623,v624,v625,v626,v627,v628,v629]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF588N42
