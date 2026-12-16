import Rim

namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Real

set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def keep : List Face := [(1,2,4),(1,3,5),(1,4,5),(2,3,6),(2,4,6),(3,5,7),
    (3,6,7),(4,5,8),(4,6,9),(4,8,9),(5,7,8),(6,7,9)]
def left : List Face := [(0,1,2),(0,1,3),(0,2,3)]
def right : List Face := [(7,8,10),(7,9,10),(8,9,10)]
def orig := left ++ keep ++ right
def reduced := keep ++ [(1,2,3),(7,8,9)]

theorem orig_eq : faces 260 = orig := by decide +kernel

noncomputable def turn (p : Configuration 11) (fs : List Face) (i : Idx) :=
    ((fs.filter (fun g => hasVertex g i)).map
      (fun g => ang p i (others g i).1 (others g i).2)).sum

theorem turn_append (p : Configuration 11) (f g : List Face) (i : Idx) :
    turn p (f++g) i = turn p f i + turn p g i := by
  simp only [turn,List.filter_append,List.map_append,List.sum_append]

theorem orig_turn {p : Configuration 11} (hp : physical p orig) (i : Idx) :
    turn p orig i = 2*π :=
  Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i

structure Handoff (p : Configuration 11) : Prop where
  physical11 : physical p orig
  leftComb : PosComb p 0 1 2 3
  rightComb : PosComb p 10 7 8 9
  leftRim : Rim p 1 2 3
  rightRim : Rim p 7 8 9
  angles : ∀ i : Idx, i ≠ 0 → i ≠ 10 → turn p reduced i = 2*π

theorem direct {p : Configuration 11} (hp : physical p orig) : Handoff p := by
  have t012 : tri orig 0 1 2 := by unfold tri; decide
  have t013 : tri orig 0 1 3 := by unfold tri; decide
  have t023 : tri orig 0 2 3 := by unfold tri; decide
  have t78 : tri orig 10 7 8 := by unfold tri; decide
  have t79 : tri orig 10 7 9 := by unfold tri; decide
  have t89 : tri orig 10 8 9 := by unfold tri; decide
  have h0 := orig_turn hp 0
  have h10 := orig_turn hp 10
  change ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0)) = 2*π at h0
  change ang p 10 7 8 + (ang p 10 7 9 + (ang p 10 8 9 + 0)) = 2*π at h10
  rw [add_zero,← add_assoc] at h0 h10
  have hL := fan_comb hp t012 t013 t023 h0
  have hR := fan_comb hp t78 t79 t89 h10
  obtain ⟨c1,c2,c12,-⟩ := t012.info hp
  have c3 := (t013.info hp).2.1
  obtain ⟨c7,c8,c78,-⟩ := t78.info hp
  have c9 := (t79.info hp).2.1
  refine ⟨hp,hL,hR,hL.rim hp.1 c1 c2 c3 c12,hR.rim hp.1 c7 c8 c9 c78,?_⟩
  have v1 := hL.corner hp.1 c1.rev
  have v2 := hL.rotate.corner hp.1 c2.rev
  have v3 := hL.rotate.rotate.corner hp.1 c3.rev
  have v7 := hR.corner hp.1 c7.rev
  have v8 := hR.rotate.corner hp.1 c8.rev
  have v9 := hR.rotate.rotate.corner hp.1 c9.rev
  intro i h₀ h₁
  rw [← orig_turn hp i,reduced,orig,turn_append,turn_append,turn_append]
  suffices cut : turn p [(1,2,3),(7,8,9)] i = turn p left i + turn p right i by
    rw [cut];abel
  fin_cases i
  · contradiction
  · change (ang p 1 2 3 + 0) = (ang p 1 2 0 + (ang p 1 3 0 + 0)) + 0
    simp only [ang_comm p,add_zero,zero_add] at v1 ⊢
    linarith only [v1]
  · change (ang p 2 3 1 + 0) = (ang p 2 0 1 + (ang p 2 3 0 + 0)) + 0
    simp only [ang_comm p,add_zero,zero_add] at v2 ⊢
    linarith only [v2]
  · change (ang p 3 1 2 + 0) = (ang p 3 0 1 + (ang p 3 0 2 + 0)) + 0
    simp only [ang_comm p,add_zero,zero_add] at v3 ⊢
    linarith only [v3]
  · change 0 = 0 + 0
    exact (zero_add 0).symm
  · change 0 = 0 + 0
    exact (zero_add 0).symm
  · change 0 = 0 + 0
    exact (zero_add 0).symm
  · change (ang p 7 8 9 + 0) = 0 + (ang p 7 8 10 + (ang p 7 9 10 + 0))
    simp only [ang_comm p,add_zero,zero_add] at v7 ⊢
    linarith only [v7]
  · change (ang p 8 9 7 + 0) = 0 + (ang p 8 10 7 + (ang p 8 9 10 + 0))
    simp only [ang_comm p,add_zero,zero_add] at v8 ⊢
    linarith only [v8]
  · change (ang p 9 7 8 + 0) = 0 + (ang p 9 10 7 + (ang p 9 10 8 + 0))
    simp only [ang_comm p,add_zero,zero_add] at v9 ⊢
    linarith only [v9]
  · contradiction

theorem handoff {p : Configuration 11} (h : Registered.Cell 260 p) :
    ∃ σ : Equiv.Perm (Fin 11), Handoff (p ∘ σ) := by
  obtain ⟨t,ht,σ,hp⟩ := h
  have e : t = 260 := Fin.ext ht
  rw [e,orig_eq] at hp
  exact ⟨σ,direct hp⟩

end Thomson.G260
#print axioms Thomson.G260.handoff
