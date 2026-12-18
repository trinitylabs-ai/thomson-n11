import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF882N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v882 : Nat := laneScratch% 2519228186625
def v883 : Nat := laneScratch% 2519228186626
def v884 : Nat := laneScratch% 2519228186627
def v885 : Nat := laneScratch% 2519228186628
def v886 : Nat := laneScratch% 2519228186629
def v887 : Nat := laneScratch% 2519228186630
def v888 : Nat := laneScratch% 2519228186631
def v889 : Nat := laneScratch% 2519228186632
def v890 : Nat := laneScratch% 2519228186633
def v891 : Nat := laneScratch% 2519228186634
def v892 : Nat := laneScratch% 2519228186635
def v893 : Nat := laneScratch% 2519228186636
def v894 : Nat := laneScratch% 2519228186637
def v895 : Nat := laneScratch% 2519228186638
def v896 : Nat := laneScratch% 2519228186639
def v897 : Nat := laneScratch% 2519228186640
def v898 : Nat := laneScratch% 2519228186641
def v899 : Nat := laneScratch% 2519228186642
def v900 : Nat := laneScratch% 2519228186643
def v901 : Nat := laneScratch% 2519228186644
def v902 : Nat := laneScratch% 2519228186645
def v903 : Nat := laneScratch% 2519228186646
def v904 : Nat := laneScratch% 2519228186647
def v905 : Nat := laneScratch% 2519228186648
def v906 : Nat := laneScratch% 2519228186649
def v907 : Nat := laneScratch% 2519228186650
def v908 : Nat := laneScratch% 2519228186651
def v909 : Nat := laneScratch% 2519228186652
def v910 : Nat := laneScratch% 2519228186653
def v911 : Nat := laneScratch% 2519228186654
def v912 : Nat := laneScratch% 2519228186655
def v913 : Nat := laneScratch% 2519228186656
def v914 : Nat := laneScratch% 2519228186657
def v915 : Nat := laneScratch% 2519228186658
def v916 : Nat := laneScratch% 2519228186659
def v917 : Nat := laneScratch% 2519228186660
def v918 : Nat := laneScratch% 2519228186661
def v919 : Nat := laneScratch% 2519228186662
def v920 : Nat := laneScratch% 2519228186663
def v921 : Nat := laneScratch% 2519228186664
def v922 : Nat := laneScratch% 2519228186665
def v923 : Nat := laneScratch% 2519228186666
def r : Triple := ⟨(Int.ofNat (laneScratch% 2519228186667)),(Int.ofNat (laneScratch% 2519228186668)),(Int.ofNat (laneScratch% 2519228186669))⟩
def cols : List Nat := [v882,v883,v884,v885,v886,v887,v888,v889,v890,v891,v892,v893,v894,v895,v896,v897,v898,v899,v900,v901,v902,v903,v904,v905,v906,v907,v908,v909,v910,v911,v912,v913,v914,v915,v916,v917,v918,v919,v920,v921,v922,v923]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF882N42
