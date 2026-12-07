import census_bridge.triangulation.TrackA.CertData.SplitL5
import census_bridge.triangulation.TrackA.CertData.SplitL6
import census_bridge.triangulation.TrackA.CertData.SplitL7
import census_bridge.triangulation.TrackA.CertData.SplitL8
import census_bridge.triangulation.TrackA.CertData.SplitL9
import census_bridge.triangulation.TrackA.CertData.SplitL10_0
import census_bridge.triangulation.TrackA.CertData.SplitL10_1
import census_bridge.triangulation.TrackA.CertData.SplitL10_2
import census_bridge.triangulation.TrackA.CertData.SplitL10_3
import census_bridge.triangulation.TrackA.CertData.SplitL11_0
import census_bridge.triangulation.TrackA.CertData.SplitL11_1
import census_bridge.triangulation.TrackA.CertData.SplitL11_2
import census_bridge.triangulation.TrackA.CertData.SplitL11_3
import census_bridge.triangulation.TrackA.CertData.SplitL11_4
import census_bridge.triangulation.TrackA.CertData.SplitL11_5
import census_bridge.triangulation.TrackA.CertData.SplitL11_6
import census_bridge.triangulation.TrackA.CertData.SplitL11_7
import census_bridge.triangulation.TrackA.CertData.SplitL11_8
import census_bridge.triangulation.TrackA.CertData.SplitL11_9
import census_bridge.triangulation.TrackA.CertData.SplitL11_10
import census_bridge.triangulation.TrackA.CertData.SplitL11_11
import census_bridge.triangulation.TrackA.CertData.SplitL11_12
import census_bridge.triangulation.TrackA.CertData.SplitL11_13
import census_bridge.triangulation.TrackA.CertData.SplitL11_14
import census_bridge.triangulation.TrackA.CertData.SplitL11_15

namespace Thomson.DelaunayHandoff.SphereTriang.CertData
open SplitCheck

theorem all_levels_covered (n : Nat) (hn5 : 5 ≤ n) (hn11 : n ≤ 11)
    (pid : Nat) (hpid : pid < mapCount (n - 1))
    (v : Nat) (hv : v < n - 1)
    (a b side : Nat)
    (hab : (a, b) ∈ orderedPairs (linkVertsList (n - 1) (decodeFaces (2 * (n - 1) - 4) (mapWord (n - 1) pid)) v))
    (hside : side < 2) :
    ∃ cid < mapCount n, ∃ permWord : Nat,
      checkOneRow (n - 1) (decodeFaces (2 * (n - 1) - 4) (mapWord (n - 1) pid))
        (linkCycle (n - 1) (decodeFaces (2 * (n - 1) - 4) (mapWord (n - 1) pid)) v)
        v a b side (mapMask n cid) permWord = true := by
  have hn : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SplitL5.covered pid (Nat.zero_le _) hpid v hv a b side hab hside
  · exact SplitL6.covered pid (Nat.zero_le _) hpid v hv a b side hab hside
  · exact SplitL7.covered pid (Nat.zero_le _) hpid v hv a b side hab hside
  · exact SplitL8.covered pid (Nat.zero_le _) hpid v hv a b side hab hside
  · exact SplitL9.covered pid (Nat.zero_le _) hpid v hv a b side hab hside
  · if h0 : pid < 13 then
      exact SplitL10_0.covered pid (by omega) h0 v hv a b side hab hside
    else
    if h13 : pid < 26 then
      exact SplitL10_1.covered pid (by omega) h13 v hv a b side hab hside
    else
    if h26 : pid < 38 then
      exact SplitL10_2.covered pid (by omega) h26 v hv a b side hab hside
    else
      exact SplitL10_3.covered pid (by omega) hpid v hv a b side hab hside
  · if h0 : pid < 15 then
      exact SplitL11_0.covered pid (by omega) h0 v hv a b side hab hside
    else
    if h15 : pid < 30 then
      exact SplitL11_1.covered pid (by omega) h15 v hv a b side hab hside
    else
    if h30 : pid < 45 then
      exact SplitL11_2.covered pid (by omega) h30 v hv a b side hab hside
    else
    if h45 : pid < 60 then
      exact SplitL11_3.covered pid (by omega) h45 v hv a b side hab hside
    else
    if h60 : pid < 75 then
      exact SplitL11_4.covered pid (by omega) h60 v hv a b side hab hside
    else
    if h75 : pid < 90 then
      exact SplitL11_5.covered pid (by omega) h75 v hv a b side hab hside
    else
    if h90 : pid < 105 then
      exact SplitL11_6.covered pid (by omega) h90 v hv a b side hab hside
    else
    if h105 : pid < 120 then
      exact SplitL11_7.covered pid (by omega) h105 v hv a b side hab hside
    else
    if h120 : pid < 135 then
      exact SplitL11_8.covered pid (by omega) h120 v hv a b side hab hside
    else
    if h135 : pid < 150 then
      exact SplitL11_9.covered pid (by omega) h135 v hv a b side hab hside
    else
    if h150 : pid < 165 then
      exact SplitL11_10.covered pid (by omega) h150 v hv a b side hab hside
    else
    if h165 : pid < 180 then
      exact SplitL11_11.covered pid (by omega) h165 v hv a b side hab hside
    else
    if h180 : pid < 195 then
      exact SplitL11_12.covered pid (by omega) h180 v hv a b side hab hside
    else
    if h195 : pid < 210 then
      exact SplitL11_13.covered pid (by omega) h195 v hv a b side hab hside
    else
    if h210 : pid < 225 then
      exact SplitL11_14.covered pid (by omega) h210 v hv a b side hab hside
    else
      exact SplitL11_15.covered pid (by omega) hpid v hv a b side hab hside

end Thomson.DelaunayHandoff.SphereTriang.CertData
#print axioms Thomson.DelaunayHandoff.SphereTriang.CertData.all_levels_covered
