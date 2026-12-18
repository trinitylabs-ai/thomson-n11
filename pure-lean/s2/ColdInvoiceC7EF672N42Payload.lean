import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF672N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v672 : Nat := laneScratch% 2517466363905
def v673 : Nat := laneScratch% 2517466363906
def v674 : Nat := laneScratch% 2517466363907
def v675 : Nat := laneScratch% 2517466363908
def v676 : Nat := laneScratch% 2517466363909
def v677 : Nat := laneScratch% 2517466363910
def v678 : Nat := laneScratch% 2517466363911
def v679 : Nat := laneScratch% 2517466363912
def v680 : Nat := laneScratch% 2517466363913
def v681 : Nat := laneScratch% 2517466363914
def v682 : Nat := laneScratch% 2517466363915
def v683 : Nat := laneScratch% 2517466363916
def v684 : Nat := laneScratch% 2517466363917
def v685 : Nat := laneScratch% 2517466363918
def v686 : Nat := laneScratch% 2517466363919
def v687 : Nat := laneScratch% 2517466363920
def v688 : Nat := laneScratch% 2517466363921
def v689 : Nat := laneScratch% 2517466363922
def v690 : Nat := laneScratch% 2517466363923
def v691 : Nat := laneScratch% 2517466363924
def v692 : Nat := laneScratch% 2517466363925
def v693 : Nat := laneScratch% 2517466363926
def v694 : Nat := laneScratch% 2517466363927
def v695 : Nat := laneScratch% 2517466363928
def v696 : Nat := laneScratch% 2517466363929
def v697 : Nat := laneScratch% 2517466363930
def v698 : Nat := laneScratch% 2517466363931
def v699 : Nat := laneScratch% 2517466363932
def v700 : Nat := laneScratch% 2517466363933
def v701 : Nat := laneScratch% 2517466363934
def v702 : Nat := laneScratch% 2517466363935
def v703 : Nat := laneScratch% 2517466363936
def v704 : Nat := laneScratch% 2517466363937
def v705 : Nat := laneScratch% 2517466363938
def v706 : Nat := laneScratch% 2517466363939
def v707 : Nat := laneScratch% 2517466363940
def v708 : Nat := laneScratch% 2517466363941
def v709 : Nat := laneScratch% 2517466363942
def v710 : Nat := laneScratch% 2517466363943
def v711 : Nat := laneScratch% 2517466363944
def v712 : Nat := laneScratch% 2517466363945
def v713 : Nat := laneScratch% 2517466363946
def r : Triple := ⟨(Int.ofNat (laneScratch% 2517466363947)),(Int.ofNat (laneScratch% 2517466363948)),(Int.ofNat (laneScratch% 2517466363949))⟩
def cols : List Nat := [v672,v673,v674,v675,v676,v677,v678,v679,v680,v681,v682,v683,v684,v685,v686,v687,v688,v689,v690,v691,v692,v693,v694,v695,v696,v697,v698,v699,v700,v701,v702,v703,v704,v705,v706,v707,v708,v709,v710,v711,v712,v713]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF672N42
