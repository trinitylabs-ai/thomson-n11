import EarlyJetJointFinal
import PrismGoal32
import SideReady42
import SideReady48
import SideReady60
import SideReady64
import SideReady67
import SideReady69
import PairOnly

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.RootCover Thomson.Prism.Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
/-- All earlier shells use restrictions of just one list of 55 pair inequalities.
In particular no earlier pairwise sign tables need to be imported a second time. -/
theorem reusePrefix69 (hp : ∀ n, SideOne (14631/20000) n) :
    Band (1/10^4) (69/100) := by
  have ht : ∀ n, IntervalOne n := by
    intro n r v hl hu hv hc
    exact hp n ((by norm_num : (0:ℝ) ≤ 11/50).trans hl)
      (hu.trans (by norm_num : (8/25:ℝ) ≤ 14631/20000)) hv hc
  have ht' : ∀ n, SideOne (21/50) n :=
    fun n => narrowSide (by norm_num : (21/50:ℝ) ≤ 14631/20000) (hp n)
  have h32 : Band (11/50) (8/25) :=
    band_congr (band_chain (grid 50 11) 4 (physical32 Thomson.Radix.PairPaid.prices ht))
      (by unfold grid; norm_num) (by unfold grid; norm_num)
  have h42 : Band (8/25) (21/50) :=
    band_congr (band_chain (grid 50 16) 4 (Cash42.physical42 Cash42.ready42 Thomson.Radix.PairPaid.prices ht'))
      (by unfold grid; norm_num) (by unfold grid; norm_num)
  have h48 : Band (21/50) (12/25) :=
    Cash48.physical48 (L:=14631/20000) Cash48.ready48 Thomson.Radix.PairPaid.prices hp
      (le_refl _) (by norm_num) (le_refl _) (by norm_num)
  have h60 : Band (12/25) (3/5) :=
    Cash60.physical60 (L:=14631/20000) Cash60.ready60 Thomson.Radix.PairPaid.prices hp
      (le_refl _) (by norm_num) (le_refl _) (by norm_num)
  have h64 : Band (3/5) (16/25) :=
    Cash64.physical64 (L:=14631/20000) Cash64.ready64 Thomson.Radix.PairPaid.prices hp
      (le_refl _) (by norm_num) (le_refl _) (by norm_num)
  have h67 : Band (16/25) (67/100) :=
    Cash67.physical67 (L:=14631/20000) Cash67.ready67 Thomson.Radix.PairPaid.prices hp
      (le_refl _) (by norm_num) (le_refl _) (by norm_num)
  have h69 : Band (67/100) (69/100) :=
    Cash69.physical69 (L:=14631/20000) Cash69.ready69 Thomson.Radix.PairPaid.prices hp
      (le_refl _) (by norm_num) (le_refl _) (by norm_num)
  exact band_join (band_join (band_join (band_join (band_join (band_join (band_join (Thomson.EarlyJet.Kro.Joint.early) h32) h42) h48) h60) h64) h67) h69
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.reusePrefix69
