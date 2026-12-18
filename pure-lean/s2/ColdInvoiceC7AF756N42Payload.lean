import PairModelRouteLiteDeck
import PairModelRouteReady8Ok
import PairModelRouteStage
namespace Thomson.DigitRoute.Compact.Cold.C7AF756N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
def v756 : Nat := laneScratch% 2449451616257
def v757 : Nat := laneScratch% 2449451616258
def v758 : Nat := laneScratch% 2449451616259
def v759 : Nat := laneScratch% 2449451616260
def v760 : Nat := laneScratch% 2449451616261
def v761 : Nat := laneScratch% 2449451616262
def v762 : Nat := laneScratch% 2449451616263
def v763 : Nat := laneScratch% 2449451616264
def v764 : Nat := laneScratch% 2449451616265
def v765 : Nat := laneScratch% 2449451616266
def v766 : Nat := laneScratch% 2449451616267
def v767 : Nat := laneScratch% 2449451616268
def v768 : Nat := laneScratch% 2449451616269
def v769 : Nat := laneScratch% 2449451616270
def v770 : Nat := laneScratch% 2449451616271
def v771 : Nat := laneScratch% 2449451616272
def v772 : Nat := laneScratch% 2449451616273
def v773 : Nat := laneScratch% 2449451616274
def v774 : Nat := laneScratch% 2449451616275
def v775 : Nat := laneScratch% 2449451616276
def v776 : Nat := laneScratch% 2449451616277
def v777 : Nat := laneScratch% 2449451616278
def v778 : Nat := laneScratch% 2449451616279
def v779 : Nat := laneScratch% 2449451616280
def v780 : Nat := laneScratch% 2449451616281
def v781 : Nat := laneScratch% 2449451616282
def v782 : Nat := laneScratch% 2449451616283
def v783 : Nat := laneScratch% 2449451616284
def v784 : Nat := laneScratch% 2449451616285
def v785 : Nat := laneScratch% 2449451616286
def v786 : Nat := laneScratch% 2449451616287
def v787 : Nat := laneScratch% 2449451616288
def v788 : Nat := laneScratch% 2449451616289
def v789 : Nat := laneScratch% 2449451616290
def v790 : Nat := laneScratch% 2449451616291
def v791 : Nat := laneScratch% 2449451616292
def v792 : Nat := laneScratch% 2449451616293
def v793 : Nat := laneScratch% 2449451616294
def v794 : Nat := laneScratch% 2449451616295
def v795 : Nat := laneScratch% 2449451616296
def v796 : Nat := laneScratch% 2449451616297
def v797 : Nat := laneScratch% 2449451616298
def r : Triple := ⟨(Int.ofNat (laneScratch% 2449451616299)),(Int.ofNat (laneScratch% 2449451616300)),(Int.ofNat (laneScratch% 2449451616301))⟩
def cols : List Nat := [v756,v757,v758,v759,v760,v761,v762,v763,v764,v765,v766,v767,v768,v769,v770,v771,v772,v773,v774,v775,v776,v777,v778,v779,v780,v781,v782,v783,v784,v785,v786,v787,v788,v789,v790,v791,v792,v793,v794,v795,v796,v797]
theorem checkedFit : cols.all (fits (Swift.wide 240 Staging.D8.s)) = true := by decide +kernel
end
end Thomson.DigitRoute.Compact.Cold.C7AF756N42
