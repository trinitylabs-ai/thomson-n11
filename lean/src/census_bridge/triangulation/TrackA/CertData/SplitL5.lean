import census_bridge.triangulation.TrackA.CertData.CatalogMaps

namespace Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL5
open SplitCheck CertData

private def rowsOf (pid v : Nat) : List (Nat × Nat) :=
  match pid with
  | 0 =>
    match v with
    | 0 => [(0, 58950), (0, 49500), (0, 47080), (0, 62580), (0, 62800), (0, 46750)]
    | 1 => [(0, 58950), (0, 49490), (0, 47070), (0, 62580), (0, 62810), (0, 46750)]
    | 2 => [(0, 58950), (0, 49270), (0, 47070), (0, 62800), (0, 62810), (0, 47080)]
    | 3 => [(0, 62580), (0, 49270), (0, 49490), (0, 62800), (0, 62810), (0, 49500)]
    | _ => []
  | _ => []

private theorem hchk_0 : checkRangePV 4 1 wordL4 maskL5 rowsOf 0 1 = true := by decide +kernel

theorem covered (pid : Nat) (hlo : 0 ≤ pid) (hhi : pid < 1) (v : Nat) (hv : v < 4)
    (a b side : Nat) (hab : (a, b) ∈ orderedPairs (linkVertsList 4 (decodeFaces 4 (wordL4 pid)) v)) (hside : side < 2) :
    ∃ cid < 1, ∃ permWord : Nat, checkOneRow 4 (decodeFaces 4 (wordL4 pid)) (linkCycle 4 (decodeFaces 4 (wordL4 pid)) v) v a b side (maskL5 cid) permWord = true := by
    exact checkRangePV_sound 4 1 wordL4 maskL5 rowsOf 0 1 hchk_0 pid (by omega) hhi v hv a b side hab hside

end Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL5
#print axioms Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL5.covered
