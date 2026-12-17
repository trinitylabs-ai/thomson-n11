import EarlyJetJointFinal
import RootSide32
import RootSide42
import RootSide45
import RootSide48
import RootSide60
import RootSide64
import RootSide67
import RootSide69
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.RootCover
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
theorem registeredThrough69 (k : ℕ) (hk : k ≤ 23) :
    Band (grid 100 45 k) (grid 100 45 (k+1)) := by
  by_cases ha : k ≤ 2
  · exact bandSide48 k ha
  by_cases hb : k ≤ 14
  · exact bandSide60 k (by omega) hb
  by_cases hc : k ≤ 18
  · exact bandSide64 k (by omega) hc
  by_cases hd : k ≤ 21
  · exact bandSide67 k (by omega) hd
  exact bandSide69 k (by omega) hk
theorem contiguous69 : Band (1 / 10 ^ 4) (69 / 100) := by
  have a0 : grid 50 11 0 = 11 / 50 := by unfold grid; norm_num
  have a1 : grid 50 11 (4 + 1) = 8 / 25 := by unfold grid; norm_num
  have b0 : grid 50 16 0 = 8 / 25 := by unfold grid; norm_num
  have b1 : grid 50 16 (4 + 1) = 21 / 50 := by unfold grid; norm_num
  have c0 : grid 100 45 0 = 9 / 20 := by unfold grid; norm_num
  have c1 : grid 100 45 (23 + 1) = 69 / 100 := by unfold grid; norm_num
  have hA : Band (11 / 50) (8 / 25) :=
    band_congr (band_chain (grid 50 11) 4 IntervalPool.bandSide32) a0 a1
  have hB : Band (8 / 25) (21 / 50) :=
    band_congr (band_chain (grid 50 16) 4 bandSide42) b0 b1
  have hC : Band (9 / 20) (69 / 100) :=
    band_congr (band_chain (grid 100 45) 23 registeredThrough69) c0 c1
  have h1 : Band (1 / 10 ^ 4) (8 / 25) := band_join Thomson.EarlyJet.Kro.Joint.early hA
  have h2 : Band (1 / 10 ^ 4) (21 / 50) := band_join h1 hB
  have h3 : Band (1 / 10 ^ 4) (9 / 20) := band_join h2 bandSide45
  have h4 : Band (1 / 10 ^ 4) (69 / 100) := band_join h3 hC
  exact h4
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.registeredThrough69
#print axioms Thomson.PackedShell.Stencil.contiguous69
