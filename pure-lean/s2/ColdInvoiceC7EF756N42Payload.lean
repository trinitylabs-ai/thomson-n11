import PairModelRouteLiteDeck
import PairModelRouteReady7Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7EF756N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v756 : Nat := laneScratch% 2518171092993
def v757 : Nat := laneScratch% 2518171092994
def v758 : Nat := laneScratch% 2518171092995
def v759 : Nat := laneScratch% 2518171092996
def v760 : Nat := laneScratch% 2518171092997
def v761 : Nat := laneScratch% 2518171092998
def v762 : Nat := laneScratch% 2518171092999
def v763 : Nat := laneScratch% 2518171093000
def v764 : Nat := laneScratch% 2518171093001
def v765 : Nat := laneScratch% 2518171093002
def v766 : Nat := laneScratch% 2518171093003
def v767 : Nat := laneScratch% 2518171093004
def v768 : Nat := laneScratch% 2518171093005
def v769 : Nat := laneScratch% 2518171093006
def v770 : Nat := laneScratch% 2518171093007
def v771 : Nat := laneScratch% 2518171093008
def v772 : Nat := laneScratch% 2518171093009
def v773 : Nat := laneScratch% 2518171093010
def v774 : Nat := laneScratch% 2518171093011
def v775 : Nat := laneScratch% 2518171093012
def v776 : Nat := laneScratch% 2518171093013
def v777 : Nat := laneScratch% 2518171093014
def v778 : Nat := laneScratch% 2518171093015
def v779 : Nat := laneScratch% 2518171093016
def v780 : Nat := laneScratch% 2518171093017
def v781 : Nat := laneScratch% 2518171093018
def v782 : Nat := laneScratch% 2518171093019
def v783 : Nat := laneScratch% 2518171093020
def v784 : Nat := laneScratch% 2518171093021
def v785 : Nat := laneScratch% 2518171093022
def v786 : Nat := laneScratch% 2518171093023
def v787 : Nat := laneScratch% 2518171093024
def v788 : Nat := laneScratch% 2518171093025
def v789 : Nat := laneScratch% 2518171093026
def v790 : Nat := laneScratch% 2518171093027
def v791 : Nat := laneScratch% 2518171093028
def v792 : Nat := laneScratch% 2518171093029
def v793 : Nat := laneScratch% 2518171093030
def v794 : Nat := laneScratch% 2518171093031
def v795 : Nat := laneScratch% 2518171093032
def v796 : Nat := laneScratch% 2518171093033
def v797 : Nat := laneScratch% 2518171093034
def r : Triple := ⟨(Int.ofNat (laneScratch% 2518171093035)),(Int.ofNat (laneScratch% 2518171093036)),(Int.ofNat (laneScratch% 2518171093037))⟩
def cols : List Nat := [v756,v757,v758,v759,v760,v761,v762,v763,v764,v765,v766,v767,v768,v769,v770,v771,v772,v773,v774,v775,v776,v777,v778,v779,v780,v781,v782,v783,v784,v785,v786,v787,v788,v789,v790,v791,v792,v793,v794,v795,v796,v797]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D7.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7EF756N42
