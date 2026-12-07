import census_bridge.triangulation.TrackA.CertData.CatalogMaps

namespace Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL6
open SplitCheck CertData

private def rowsOf (pid v : Nat) : List (Nat × Nat) :=
  match pid with
  | 0 =>
    match v with
    | 0 => [(0, 78915), (0, 239965), (0, 238755), (0, 77705), (0, 77485), (0, 238535)]
    | 1 => [(0, 78915), (0, 561925), (0, 559505), (0, 77705), (1, 559515), (1, 561935), (0, 721655), (0, 238535), (0, 865535), (0, 543345), (0, 544555), (0, 867955)]
    | 2 => [(0, 78915), (0, 561705), (0, 559065), (0, 77485), (1, 559515), (1, 721655), (0, 721545), (0, 238755), (0, 865535), (0, 543675), (0, 544995), (0, 868065)]
    | 3 => [(0, 77705), (0, 556865), (0, 556645), (0, 77485), (1, 561935), (1, 721655), (0, 719125), (0, 239965), (0, 867955), (0, 548515), (0, 548625), (0, 868065)]
    | 4 => [(0, 865535), (0, 719125), (0, 721545), (0, 867955), (0, 868065), (0, 721655)]
    | _ => []
  | _ => []

private theorem hchk_0 : checkRangePV 5 2 wordL5 maskL6 rowsOf 0 1 = true := by decide +kernel

theorem covered (pid : Nat) (hlo : 0 ≤ pid) (hhi : pid < 1) (v : Nat) (hv : v < 5)
    (a b side : Nat) (hab : (a, b) ∈ orderedPairs (linkVertsList 5 (decodeFaces 6 (wordL5 pid)) v)) (hside : side < 2) :
    ∃ cid < 2, ∃ permWord : Nat, checkOneRow 5 (decodeFaces 6 (wordL5 pid)) (linkCycle 5 (decodeFaces 6 (wordL5 pid)) v) v a b side (maskL6 cid) permWord = true := by
    exact checkRangePV_sound 5 2 wordL5 maskL6 rowsOf 0 1 hchk_0 pid (by omega) hhi v hv a b side hab hside

end Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL6
#print axioms Thomson.DelaunayHandoff.SphereTriang.CertData.SplitL6.covered
