import census_bridge.triangulation.TrackA.ContractionEdges
import Mathlib.Tactic

/-!
# Track A: Edge-face incidence (= 2) under contraction

Proves Condition 2 (`edge_two_faces_contractFaces`) for `contractFaces v₀ F` given
`ContractibleSetup F v₀ a₀ b₀`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

open Finset

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

private lemma incident_va_or_vb (S : ContractibleSetup F v₀ a₀ b₀)
    (u₀ : Fin m) (hvu : v₀ ≠ u₀)
    (hfu : ({v₀.castSucc, Fin.last m, u₀.castSucc} : Finset (Fin (m + 1))) ∈ F) :
    (incidentFaces (contractFaces v₀ F) {v₀, u₀}).card = 2 := by
  have hcard_eq : (incidentFaces (contractFaces v₀ F) {v₀, u₀}).card =
      ((remFaces v₀ F).filter (fun f => ({v₀, u₀} : Finset (Fin m)) ⊆ f.image (contractMap v₀))).card := by
    have himg : incidentFaces (contractFaces v₀ F) {v₀, u₀} =
        ((remFaces v₀ F).filter (fun f => ({v₀, u₀} : Finset (Fin m)) ⊆ f.image (contractMap v₀))).image
          (fun f => f.image (contractMap v₀)) := by
      ext f'
      simp only [incidentFaces, contractFaces, remFaces, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
        exact ⟨f, ⟨hf, hsub⟩, rfl⟩
      · rintro ⟨f, ⟨hf, hsub⟩, rfl⟩
        exact ⟨⟨f, hf, rfl⟩, hsub⟩
    rw [himg]
    exact Finset.card_image_of_injOn (S.image_injOn_remFaces.mono (by
      intro f hf; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hf).1))
  rw [hcard_eq]
  let fDel : Finset (Fin (m + 1)) := {v₀.castSucc, Fin.last m, u₀.castSucc}
  let A := (incidentFaces F {v₀.castSucc, u₀.castSucc}).erase fDel
  let B := (incidentFaces F {Fin.last m, u₀.castSucc}).erase fDel
  have hfilt_eq : (remFaces v₀ F).filter (fun f => ({v₀, u₀} : Finset (Fin m)) ⊆ f.image (contractMap v₀)) =
      A ∪ B := by
    ext f
    simp only [mem_filter, remFaces, mem_union, A, B, mem_erase, incidentFaces]
    constructor
    · rintro ⟨⟨hfF, hnotvw⟩, hsub⟩
      have hu_in : u₀.castSucc ∈ f := by
        obtain ⟨x, hxf, hxu⟩ := Finset.mem_image.mp (hsub (by simp : u₀ ∈ ({v₀, u₀} : Finset (Fin m))))
        cases x using Fin.lastCases with
        | last => rw [contractMap_last] at hxu; exact (hvu hxu).elim
        | cast x' => rw [contractMap_castSucc] at hxu; subst hxu; exact hxf
      have hvw_in : v₀.castSucc ∈ f ∨ Fin.last m ∈ f := by
        obtain ⟨x, hxf, hxv⟩ := Finset.mem_image.mp (hsub (by simp : v₀ ∈ ({v₀, u₀} : Finset (Fin m))))
        cases x using Fin.lastCases with
        | last => exact Or.inr hxf
        | cast x' => rw [contractMap_castSucc] at hxv; subst hxv; exact Or.inl hxf
      have hne_del : f ≠ fDel := fun heq => hnotvw ⟨by rw [heq]; simp [fDel], by rw [heq]; simp [fDel]⟩
      rcases hvw_in with hv | hw
      · left
        refine ⟨hne_del, hfF, fun x hx => ?_⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · right
        refine ⟨hne_del, hfF, fun x hx => ?_⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    · rintro (⟨hne_del, hfF, hsub⟩ | ⟨hne_del, hfF, hsub⟩)
      · have hv : v₀.castSucc ∈ f := hsub (by simp)
        have hu : u₀.castSucc ∈ f := hsub (by simp)
        have hnotvw : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
          rintro ⟨_, hw⟩
          apply hne_del
          have hs : fDel ⊆ f := by
            intro x hx; simp only [fDel, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : fDel.card = 3 := by
            dsimp [fDel]
            rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last, hvu]),
              Finset.card_pair (Fin.castSucc_ne_last u₀).symm]
          exact (Finset.eq_of_subset_of_card_le hs (by rw [S.hSphere.all_triangles f hfF, hc3])).symm
        refine ⟨⟨hfF, hnotvw⟩, fun x hx => ?_⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_image.mpr ⟨v₀.castSucc, hv, contractMap_castSucc v₀ v₀⟩
        · rw [hx]; exact Finset.mem_image.mpr ⟨u₀.castSucc, hu, contractMap_castSucc v₀ u₀⟩
      · have hw : Fin.last m ∈ f := hsub (by simp)
        have hu : u₀.castSucc ∈ f := hsub (by simp)
        have hnotvw : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
          rintro ⟨hv, _⟩
          apply hne_del
          have hs : fDel ⊆ f := by
            intro x hx; simp only [fDel, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : fDel.card = 3 := by
            dsimp [fDel]
            rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last, hvu]),
              Finset.card_pair (Fin.castSucc_ne_last u₀).symm]
          exact (Finset.eq_of_subset_of_card_le hs (by rw [S.hSphere.all_triangles f hfF, hc3])).symm
        refine ⟨⟨hfF, hnotvw⟩, fun x hx => ?_⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_image.mpr ⟨Fin.last m, hw, contractMap_last v₀⟩
        · rw [hx]; exact Finset.mem_image.mpr ⟨u₀.castSucc, hu, contractMap_castSucc v₀ u₀⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    obtain ⟨hne, hfA'⟩ := Finset.mem_erase.mp hfA
    obtain ⟨hfF, hsubA⟩ := Finset.mem_filter.mp hfA'
    obtain ⟨_, hfB'⟩ := Finset.mem_erase.mp hfB
    obtain ⟨_, hsubB⟩ := Finset.mem_filter.mp hfB'
    apply hne
    have hs : fDel ⊆ f := by
      intro x hx; simp only [fDel, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hsubA (by simp)
      · exact hsubB (by simp)
      · exact hsubA (by simp)
    have hc3 : fDel.card = 3 := by
      dsimp [fDel]
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last, hvu]),
        Finset.card_pair (Fin.castSucc_ne_last u₀).symm]
    exact (Finset.eq_of_subset_of_card_le hs (by rw [S.hSphere.all_triangles f hfF, hc3])).symm
  have hvu_edge : ({v₀.castSucc, u₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
    rw [mem_edges_iff]
    refine ⟨fDel, hfu, ?_, Finset.card_pair (fun h => hvu (Fin.castSucc_inj.mp h))⟩
    intro x hx; simp only [fDel, mem_insert, mem_singleton] at hx ⊢; tauto
  have hwu_edge : ({Fin.last m, u₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
    rw [mem_edges_iff]
    refine ⟨fDel, hfu, ?_, Finset.card_pair (Fin.castSucc_ne_last u₀).symm⟩
    intro x hx; simp only [fDel, mem_insert, mem_singleton] at hx ⊢; tauto
  have hdel_A : fDel ∈ incidentFaces F {v₀.castSucc, u₀.castSucc} := by
    refine Finset.mem_filter.mpr ⟨hfu, fun x hx => ?_⟩
    simp only [fDel, mem_insert, mem_singleton] at hx ⊢; tauto
  have hdel_B : fDel ∈ incidentFaces F {Fin.last m, u₀.castSucc} := by
    refine Finset.mem_filter.mpr ⟨hfu, fun x hx => ?_⟩
    simp only [fDel, mem_insert, mem_singleton] at hx ⊢; tauto
  have hA : A.card = 1 := by
    rw [Finset.card_erase_of_mem hdel_A, S.hSphere.edge_two_faces _ hvu_edge]
  have hB : B.card = 1 := by
    rw [Finset.card_erase_of_mem hdel_B, S.hSphere.edge_two_faces _ hwu_edge]
  rw [hfilt_eq, Finset.card_union_of_disjoint hdisj, hA, hB]

/-- Condition 2: every edge of `contractFaces v₀ F` belongs to exactly 2 faces. -/
theorem edge_two_faces_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    ∀ e' ∈ edges (contractFaces v₀ F), (incidentFaces (contractFaces v₀ F) e').card = 2 := by
  intro e' he'
  by_cases ha : e' = {v₀, a₀}
  · subst ha; exact S.incident_va_or_vb a₀ S.hv_ne_a S.hfa
  by_cases hb : e' = {v₀, b₀}
  · subst hb; exact S.incident_va_or_vb b₀ S.hv_ne_b S.hfb
  -- General case: `e' ∉ {{v₀, a₀}, {v₀, b₀}}`.
  have hcard_eq : (incidentFaces (contractFaces v₀ F) e').card =
      ((remFaces v₀ F).filter (fun f => e' ⊆ f.image (contractMap v₀))).card := by
    have himg : incidentFaces (contractFaces v₀ F) e' =
        ((remFaces v₀ F).filter (fun f => e' ⊆ f.image (contractMap v₀))).image
          (fun f => f.image (contractMap v₀)) := by
      ext f'
      simp only [incidentFaces, contractFaces, remFaces, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hsub⟩; exact ⟨f, ⟨hf, hsub⟩, rfl⟩
      · rintro ⟨f, ⟨hf, hsub⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, hsub⟩
    rw [himg]
    exact Finset.card_image_of_injOn (S.image_injOn_remFaces.mono (by
      intro f hf; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hf).1))
  rw [hcard_eq]
  rw [S.edges_contractFaces] at he'
  obtain ⟨e₀, he₀_rem, he₀_img⟩ := Finset.mem_image.mp he'
  obtain ⟨he₀_ne_vw, he₀_E⟩ := Finset.mem_erase.mp he₀_rem
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (card_of_mem_edges he₀_E)
  -- Show `(remFaces v₀ F).filter (fun f => e' ⊆ f.image φ) = incidentFaces F {x, y}`.
  have hfilt_eq : (remFaces v₀ F).filter (fun f => e' ⊆ f.image (contractMap v₀)) =
      incidentFaces F {x, y} := by
    ext f
    simp only [mem_filter, remFaces, incidentFaces]
    constructor
    · rintro ⟨⟨hfF, hnotvw⟩, hsub⟩
      refine ⟨hfF, fun z hz => ?_⟩
      have hmz : contractMap v₀ z ∈ f.image (contractMap v₀) :=
        hsub (by rw [← he₀_img]; exact Finset.mem_image_of_mem _ hz)
      obtain ⟨u, huf, huz⟩ := Finset.mem_image.mp hmz
      rcases (contractMap_eq_iff v₀ u z).mp huz with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huf
      · -- `u = v₀.castSucc ∈ f`, `z = Fin.last m ∈ {x, y}`: impossible unless the other endpoint is a common neighbor!
        exfalso
        simp only [mem_insert, mem_singleton] at hz
        have hother : ∃ t, ({x, y} : Finset (Fin (m + 1))) = {Fin.last m, t} := by
          rcases hz with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Finset.pair_comm _ _⟩
        obtain ⟨t, ht_eq⟩ := hother
        have ht_ne_w : t ≠ Fin.last m := by
          have := card_of_mem_edges he₀_E; rw [ht_eq] at this; intro h'; subst h'; simp at this
        have ht_ne_v : t ≠ v₀.castSucc := fun h' => he₀_ne_vw (by rw [ht_eq, h', Finset.pair_comm])
        cases t using Fin.lastCases with
        | last => exact ht_ne_w rfl
        | cast t₀ =>
          have ht_in_f : t₀.castSucc ∈ f := by
            have hmt : t₀ ∈ f.image (contractMap v₀) := by
              rw [← contractMap_castSucc v₀ t₀]
              exact hsub (by rw [← he₀_img, ht_eq]; exact Finset.mem_image_of_mem _ (by simp))
            obtain ⟨q, hqf, hqt⟩ := Finset.mem_image.mp hmt
            cases q using Fin.lastCases with
            | last => rw [contractMap_last] at hqt; exact (ht_ne_v (by rw [hqt])).elim
            | cast q₀ => rw [contractMap_castSucc] at hqt; subst hqt; exact hqf
          have hvt : ({v₀.castSucc, t₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
            rw [mem_edges_iff]
            refine ⟨f, hfF, ?_, Finset.card_pair ht_ne_v.symm⟩
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have hc := S.hcommon t₀.castSucc
            ((mem_linkVerts_iff_edge S.hSphere v₀.castSucc t₀.castSucc).mpr hvt)
            ((mem_linkVerts_iff_edge S.hSphere (Fin.last m) t₀.castSucc).mpr (ht_eq ▸ he₀_E))
          rcases hc with h' | h'
          · have hta : t₀ = a₀ := Fin.castSucc_inj.mp h'
            apply ha; rw [← he₀_img, ht_eq, hta]; simp
          · have htb : t₀ = b₀ := Fin.castSucc_inj.mp h'
            apply hb; rw [← he₀_img, ht_eq, htb]; simp
      · -- `u = Fin.last m ∈ f`, `z = v₀.castSucc ∈ {x, y}`: symmetric!
        exfalso
        simp only [mem_insert, mem_singleton] at hz
        have hother : ∃ t, ({x, y} : Finset (Fin (m + 1))) = {v₀.castSucc, t} := by
          rcases hz with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Finset.pair_comm _ _⟩
        obtain ⟨t, ht_eq⟩ := hother
        have ht_ne_v : t ≠ v₀.castSucc := by
          have := card_of_mem_edges he₀_E; rw [ht_eq] at this; intro h'; subst h'; simp at this
        have ht_ne_w : t ≠ Fin.last m := fun h' => he₀_ne_vw (by rw [ht_eq, h'])
        cases t using Fin.lastCases with
        | last => exact ht_ne_w rfl
        | cast t₀ =>
          have ht_in_f : t₀.castSucc ∈ f := by
            have hmt : t₀ ∈ f.image (contractMap v₀) := by
              rw [← contractMap_castSucc v₀ t₀]
              exact hsub (by rw [← he₀_img, ht_eq]; exact Finset.mem_image_of_mem _ (by simp))
            obtain ⟨q, hqf, hqt⟩ := Finset.mem_image.mp hmt
            cases q using Fin.lastCases with
            | last => rw [contractMap_last] at hqt; exact (ht_ne_v (by rw [hqt])).elim
            | cast q₀ => rw [contractMap_castSucc] at hqt; subst hqt; exact hqf
          have hwt : ({Fin.last m, t₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
            rw [mem_edges_iff]
            refine ⟨f, hfF, ?_, Finset.card_pair (Fin.castSucc_ne_last t₀).symm⟩
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have hc := S.hcommon t₀.castSucc
            ((mem_linkVerts_iff_edge S.hSphere v₀.castSucc t₀.castSucc).mpr (ht_eq ▸ he₀_E))
            ((mem_linkVerts_iff_edge S.hSphere (Fin.last m) t₀.castSucc).mpr hwt)
          rcases hc with h' | h'
          · have hta : t₀ = a₀ := Fin.castSucc_inj.mp h'
            apply ha; rw [← he₀_img, ht_eq, hta]; simp
          · have htb : t₀ = b₀ := Fin.castSucc_inj.mp h'
            apply hb; rw [← he₀_img, ht_eq, htb]; simp
    · rintro ⟨hfF, hsub⟩
      have hnotvw : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
        rintro ⟨hv, hw⟩
        have hmem : f ∈ incidentFaces F {v₀.castSucc, Fin.last m} := by
          refine Finset.mem_filter.mpr ⟨hfF, fun z hz => ?_⟩
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [S.incident_vw_eq] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · -- `{x, y} ⊆ {v, w, a}` and `{x, y} ≠ {v, w}` → `{x, y}.image φ = {v₀, a₀}`!
          have hx_in := hsub (by simp : x ∈ ({x, y} : Finset (Fin (m + 1))))
          have hy_in := hsub (by simp : y ∈ ({x, y} : Finset (Fin (m + 1))))
          simp only [mem_insert, mem_singleton] at hx_in hy_in
          rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact hxy rfl
          · exact he₀_ne_vw rfl
          · exact ha (by rw [← he₀_img]; simp)
          · exact he₀_ne_vw (Finset.pair_comm _ _)
          · exact hxy rfl
          · exact ha (by rw [← he₀_img]; simp)
          · exact ha (by rw [← he₀_img]; simp [Finset.pair_comm])
          · exact ha (by rw [← he₀_img]; simp [Finset.pair_comm])
          · exact hxy rfl
        · -- `{x, y} ⊆ {v, w, b}` and `{x, y} ≠ {v, w}` → `{x, y}.image φ = {v₀, b₀}`!
          have hx_in := hsub (by simp : x ∈ ({x, y} : Finset (Fin (m + 1))))
          have hy_in := hsub (by simp : y ∈ ({x, y} : Finset (Fin (m + 1))))
          simp only [mem_insert, mem_singleton] at hx_in hy_in
          rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact hxy rfl
          · exact he₀_ne_vw rfl
          · exact hb (by rw [← he₀_img]; simp)
          · exact he₀_ne_vw (Finset.pair_comm _ _)
          · exact hxy rfl
          · exact hb (by rw [← he₀_img]; simp)
          · exact hb (by rw [← he₀_img]; simp [Finset.pair_comm])
          · exact hb (by rw [← he₀_img]; simp [Finset.pair_comm])
          · exact hxy rfl
      refine ⟨⟨hfF, hnotvw⟩, ?_⟩
      rw [← he₀_img]
      exact Finset.image_subset_image hsub
  rw [hfilt_eq]
  exact S.hSphere.edge_two_faces {x, y} he₀_E

end Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.edge_two_faces_contractFaces
