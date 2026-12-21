import AnchorBatch000
import AnchorBatch001
import AnchorBatch002
import AnchorBatch003
import AnchorBatch004
import AnchorBatch005
import AnchorBatch006
import AnchorBatch007
import AnchorBatch008
import AnchorBatch009
import AnchorBatch010
import AnchorBatch011
import AnchorBatch012
import AnchorBatch013
import AnchorBatch014
import AnchorBatch015
import AnchorBatch016
import AnchorBatch017
import AnchorBatch018
import AnchorBatch019
import AnchorBatch020
import AnchorBatch021
import AnchorBatch022
import AnchorBatch023
import AnchorBatch024
import AnchorBatch025
import AnchorBatch026
import AnchorBatch027
import AnchorBatch028
import AnchorBatch029
import AnchorBatch030
import AnchorBatch031
import AnchorBatch032
import AnchorBatch033
import AnchorBatch034
import AnchorBatch035
import AnchorBatch036
namespace Anchor725
set_option Elab.async true
set_option maxHeartbeats 8800000
set_option maxRecDepth 45000
noncomputable section
def allParts : List (List (List A)) := [AnchorBatch000.parts,AnchorBatch001.parts,AnchorBatch002.parts,AnchorBatch003.parts,AnchorBatch004.parts,AnchorBatch005.parts,AnchorBatch006.parts,AnchorBatch007.parts,AnchorBatch008.parts,AnchorBatch009.parts,AnchorBatch010.parts,AnchorBatch011.parts,AnchorBatch012.parts,AnchorBatch013.parts,AnchorBatch014.parts,AnchorBatch015.parts,AnchorBatch016.parts,AnchorBatch017.parts,AnchorBatch018.parts,AnchorBatch019.parts,AnchorBatch020.parts,AnchorBatch021.parts,AnchorBatch022.parts,AnchorBatch023.parts,AnchorBatch024.parts,AnchorBatch025.parts,AnchorBatch026.parts,AnchorBatch027.parts,AnchorBatch028.parts,AnchorBatch029.parts,AnchorBatch030.parts,AnchorBatch031.parts,AnchorBatch032.parts,AnchorBatch033.parts,AnchorBatch034.parts,AnchorBatch035.parts,AnchorBatch036.parts]
theorem all_ok : allParts.all (fun l => l.all (fun f => f.all check)) = true := by
  simp only [allParts,List.all_cons,List.all_nil,Bool.and_self,
    AnchorBatch000.paid,
    AnchorBatch001.paid,
    AnchorBatch002.paid,
    AnchorBatch003.paid,
    AnchorBatch004.paid,
    AnchorBatch005.paid,
    AnchorBatch006.paid,
    AnchorBatch007.paid,
    AnchorBatch008.paid,
    AnchorBatch009.paid,
    AnchorBatch010.paid,
    AnchorBatch011.paid,
    AnchorBatch012.paid,
    AnchorBatch013.paid,
    AnchorBatch014.paid,
    AnchorBatch015.paid,
    AnchorBatch016.paid,
    AnchorBatch017.paid,
    AnchorBatch018.paid,
    AnchorBatch019.paid,
    AnchorBatch020.paid,
    AnchorBatch021.paid,
    AnchorBatch022.paid,
    AnchorBatch023.paid,
    AnchorBatch024.paid,
    AnchorBatch025.paid,
    AnchorBatch026.paid,
    AnchorBatch027.paid,
    AnchorBatch028.paid,
    AnchorBatch029.paid,
    AnchorBatch030.paid,
    AnchorBatch031.paid,
    AnchorBatch032.paid,
    AnchorBatch033.paid,
    AnchorBatch034.paid,
    AnchorBatch035.paid,
    AnchorBatch036.paid]
def allRows : List A := allParts.flatten.flatten
theorem ordering : allRows.map A.id = List.range 4624 := by decide +kernel

theorem selected {i : Nat} (hi : i < 4624) :
    ∃ a ∈ allRows, a.id = i ∧ check a = true := by
  have he : i ∈ allRows.map A.id := by rw [ordering];exact List.mem_range.mpr hi
  obtain ⟨a,ha,ei⟩ := List.mem_map.mp he
  refine ⟨a,ha,ei,?_⟩
  obtain ⟨l,hl,h⟩ := List.mem_flatten.mp ha
  obtain ⟨m,hm,hl⟩ := List.mem_flatten.mp hl
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_ok m hm) l hl) a h
end
end Anchor725
#print axioms Anchor725.ordering
#print axioms Anchor725.selected
