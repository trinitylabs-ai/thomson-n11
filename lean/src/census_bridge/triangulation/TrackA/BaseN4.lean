import census_bridge.triangulation.Core

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-- The canonical 4-vertex tetrahedron: all 4 triples in `Fin 4`. -/
def tetrahedron : Triangulation 4 :=
  (Finset.univ : Finset (Fin 4)).powersetCard 3

/-- Every 4-vertex combinatorial sphere triangulation is literally the tetrahedron. -/
theorem simplicialSphere_four_eq_tetrahedron {F : Triangulation 4}
    (h : SimplicialSphere 4 F) : F = tetrahedron := by
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ f, h.all_triangles f hf⟩
  · have hcard : F.card = 4 := by
      have hi := h.card_faces_int
      omega
    have ht : tetrahedron.card = 4 := by decide
    omega

/-- Base case (`V = 4`) for Track A induction: every 4-vertex sphere triangulation
is isomorphic to `tetrahedron` (in fact equal via the identity permutation). -/
theorem simplicialSphere_four_isomorphic {F : Triangulation 4}
    (h : SimplicialSphere 4 F) : Isomorphic tetrahedron F :=
  ⟨Equiv.refl (Fin 4), by rw [relabel_id, simplicialSphere_four_eq_tetrahedron h]⟩

/-- Sanity check: the canonical tetrahedron satisfies `SimplicialSphere 4`. -/
theorem tetrahedron_is_simplicialSphere : SimplicialSphere 4 tetrahedron where
  all_triangles := by
    intro f hf
    exact (Finset.mem_powersetCard.mp hf).2
  edge_two_faces := by decide +kernel
  link_single_cycle := by
    intro v
    fin_cases v
    · refine ⟨3, le_rfl, ⟨![1, 2, 3], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
    · refine ⟨3, le_rfl, ⟨![0, 2, 3], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
    · refine ⟨3, le_rfl, ⟨![0, 1, 3], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
    · refine ⟨3, le_rfl, ⟨![0, 1, 2], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  connected := by
    intro u v
    by_cases huv : u = v
    · subst huv
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      unfold adj
      revert u v huv
      decide +kernel
  euler := by decide +kernel

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.simplicialSphere_four_eq_tetrahedron
#print axioms Thomson.DelaunayHandoff.SphereTriang.simplicialSphere_four_isomorphic
#print axioms Thomson.DelaunayHandoff.SphereTriang.tetrahedron_is_simplicialSphere
