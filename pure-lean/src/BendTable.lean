import PriceFive
namespace Thomson.Price13.Bend
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Sectors
set_option maxHeartbeats 0
set_option maxRecDepth 12000
abbrev Corner := Key × ℕ × ℕ
abbrev Hinges := Key × ℕ × ℕ × ℕ
def three (t : Triangle) : List Corner :=
  let f := rates.faces.getD t.kind default
  [(key t.j t.k,t.i,f.x),(key t.k t.i,t.j,f.y),(key t.i t.j,t.k,f.z)]
def each (m : Chart) (e : Side) : Hinges :=
  let ab := (e.u,e.v)
  let l := ((m.faces.flatMap three).filter (fun c => c.1 == ab)).map (fun c => c.2.1)
  (ab,e.kind,l.getD 0 11,l.getD 1 11)
def pieces (h : Hinges) : List Corner := [(h.1,h.2.2.1,h.2.1),(h.1,h.2.2.2,h.2.1)]
def pairFace (q : Key) (c : ℕ) : Face := asFace ⟨q.1,q.2,c,0⟩
def den (f : Face) := f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2
def cyclic (f : Face) (a b c : Fin 11) := Rot f a b c ∨ Rot f b a c
instance (f : Face) : Decidable (den f) := by unfold den; infer_instance
instance (f : Face) (a b c : Fin 11) : Decidable (cyclic f a b c) := by unfold cyclic Rot; infer_instance
def legal (fs : List Face) (h : Hinges) : Prop :=
  let f := pairFace h.1 h.2.2.1
  let g := pairFace h.1 h.2.2.2
  let a := node h.1.1
  let b := node h.1.2
  0 ≤ (rates.edges.getD h.2.1 default).beta ∧ f ∈ fs ∧ g ∈ fs ∧ f ≠ g ∧ den f ∧ den g ∧
  cyclic f a b (node h.2.2.1) ∧ cyclic g a b (node h.2.2.2)
instance (fs : List Face) (h : Hinges) : Decidable (legal fs h) := by
  unfold legal; dsimp only; infer_instance
def aligned (m : Chart) : Prop :=
  (m.faces.flatMap three).isPerm ((m.edges.map (each m)).flatMap pieces) = true ∧
  ∀ h ∈ m.edges.map (each m), legal (m.faces.map asFace) h
instance (m : Chart) : Decidable (aligned m) := by unfold aligned; infer_instance
theorem aligned_all (g : ℕ) (hg : g ∈ chosen) : aligned (chart g) := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end Thomson.Price13.Bend
#print axioms Thomson.Price13.Bend.aligned_all
