import CapCeil.CapW05Finish
namespace Thomson.CapFast.W05Span
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
theorem pack {x : Option (List RowZ)} {p : List RowZ} {r : RowZ}
    (h : Aligned x p) (e : mergeAllZ 20 p = r) : Aligned x [r] := by
  obtain ⟨raw,hr,hv⟩ := h
  exact ⟨raw,hr,fun k => by rw [hv,← e,val_merge]⟩
end Thomson.CapFast.W05Span
