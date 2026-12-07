import Mathlib.Tactic

namespace Thomson.DelaunayHandoff.Catalog

/-- The Euler and incidence identity forces a link with at most five sites. -/
theorem small_link {n : ℕ} (d : Fin n → ℕ) (euler : (∑ v, d v) + 12 = 6*n) :
    ∃ v, d v ≤ 5 := by
  by_contra! hh
  have ge : ∑ _ : Fin n, 6 ≤ ∑ i, d i := Finset.sum_le_sum (fun i _ => hh i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ge
  omega

/-- Chord ends cannot cover a link of degree three, four or five if at most d-3
chords occur. Each pair is counted in one orientation only, with no restrictions
on which other vertices occur in the complementary disk. -/
theorem exposed_link_vertex {d : ℕ} (C : Finset (Fin d × Fin d))
    (h3 : 3 ≤ d) (h5 : d ≤ 5) (hn : C.card ≤ d-3) :
    ∃ w : Fin d, ∀ e ∈ C, e.1 ≠ w ∧ e.2 ≠ w := by
  classical
  let E := (C.image Prod.fst) ∪ (C.image Prod.snd)
  have hcard : E.card ≤ C.card + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have lt : E.card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, h⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨w, fun e he => ⟨?_,?_⟩⟩
  · intro eq
    exact h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,eq⟩))
  · intro eq
    exact h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,eq⟩))

/-- A registered list of link chords accounts for every common neighbor outside
the two boundary neighbors. The returned edge has no extra common neighbor.
The sphere-preserving contraction and the physical embedding are separate. -/
theorem edge_has_two_neighbors {d : ℕ} {V : Type*} (C : Finset (Fin d × Fin d))
    (prev next : Fin d → V) (common : Fin d → V → Prop)
    (left : ∀ w, common w (prev w)) (right : ∀ w, common w (next w))
    (covers : ∀ w q, common w q → q ≠ prev w → q ≠ next w →
      ∃ e ∈ C, e.1 = w ∨ e.2 = w)
    (h3 : 3 ≤ d) (h5 : d ≤ 5) (hn : C.card ≤ d-3) :
    ∃ w, ∀ q, common w q ↔ q = prev w ∨ q = next w := by
  obtain ⟨w,hw⟩ := exposed_link_vertex C h3 h5 hn
  refine ⟨w,fun q => ⟨?_,?_⟩⟩
  · intro h
    by_contra! neg
    obtain ⟨e,he,z⟩ := covers w q h neg.1 neg.2
    exact z.elim (hw e he).1 (hw e he).2
  · rintro (rfl|rfl)
    · exact left w
    · exact right w

/-- For five cyclically ordered neighbors the five possible diagonals are (k,k+2)
mod 5. Consecutive diagonal labels alternate in this order. The noncrossing
condition alone forces some endpoint to touch no diagonal. -/
theorem five_link (C : Fin 5 → Bool) (nc : ∀ i, C i = true → C (i+1) = false) :
    ∃ w, C w = false ∧ C (w+3) = false := by
  revert nc C
  decide +kernel

end Thomson.DelaunayHandoff.Catalog
#print axioms Thomson.DelaunayHandoff.Catalog.small_link
#print axioms Thomson.DelaunayHandoff.Catalog.exposed_link_vertex
#print axioms Thomson.DelaunayHandoff.Catalog.edge_has_two_neighbors
#print axioms Thomson.DelaunayHandoff.Catalog.five_link
