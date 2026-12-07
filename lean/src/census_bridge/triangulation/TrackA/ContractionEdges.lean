import census_bridge.triangulation.TrackA.ContractionSphere
import Mathlib.Tactic

/-!
# Track A: Edge incidence, connectivity, and Euler's formula under contraction

Proves Conditions 2, 4a, and 4b for `contractFaces v₀ F` given `ContractibleSetup F v₀ a₀ b₀`:
- `edges_contractFaces` and `card_edges_contractFaces` (`E' = E - 3`)
- `euler_contractFaces` (`V' - E' + F' = 2`)
- `edge_two_faces_contractFaces` (every edge of `F'` belongs to exact 2 faces)
- `connected_contractFaces` (1-skeleton of `F'` is connected)
-/

namespace Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

open Finset

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

lemma pair_image_contractMap (v₀ : Fin m) (x y : Fin (m + 1)) :
    ({x, y} : Finset (Fin (m + 1))).image (contractMap v₀) =
      {contractMap v₀ x, contractMap v₀ y} := by
  ext z; simp

lemma vw_mem_edges (S : ContractibleSetup F v₀ a₀ b₀) :
    ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨_, S.hfa, ?_, Finset.card_pair (Fin.castSucc_ne_last v₀)⟩
  intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto

lemma va_mem_edges (S : ContractibleSetup F v₀ a₀ b₀) :
    ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨_, S.hfa, ?_, Finset.card_pair (fun h => S.hv_ne_a (Fin.castSucc_inj.mp h))⟩
  intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto

lemma vb_mem_edges (S : ContractibleSetup F v₀ a₀ b₀) :
    ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨_, S.hfb, ?_, Finset.card_pair (fun h => S.hv_ne_b (Fin.castSucc_inj.mp h))⟩
  intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto

lemma wa_mem_edges (S : ContractibleSetup F v₀ a₀ b₀) :
    ({Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨_, S.hfa, ?_, Finset.card_pair (Fin.castSucc_ne_last a₀).symm⟩
  intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto

lemma wb_mem_edges (S : ContractibleSetup F v₀ a₀ b₀) :
    ({Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨_, S.hfb, ?_, Finset.card_pair (Fin.castSucc_ne_last b₀).symm⟩
  intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto

/-- Every edge of `F` other than `{v, w}` lies in at least one face of `remFaces v₀ F`. -/
lemma exists_remFace_of_edge_ne_vw (S : ContractibleSetup F v₀ a₀ b₀)
    {e : Finset (Fin (m + 1))} (he : e ∈ edges F)
    (hne : e ≠ {v₀.castSucc, Fin.last m}) :
    ∃ f ∈ remFaces v₀ F, e ⊆ f := by
  by_contra hnone
  push Not at hnone
  have hsub : incidentFaces F e ⊆ incidentFaces F {v₀.castSucc, Fin.last m} := by
    intro f hf
    obtain ⟨hfF, hef⟩ := Finset.mem_filter.mp hf
    have hnotrem : f ∉ remFaces v₀ F := fun hr => hnone f hr hef
    have hvw : v₀.castSucc ∈ f ∧ Fin.last m ∈ f := by
      by_contra h'
      exact hnotrem (Finset.mem_filter.mpr ⟨hfF, h'⟩)
    obtain ⟨hv, hw⟩ := hvw
    refine Finset.mem_filter.mpr ⟨hfF, fun x hx => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard1 : (incidentFaces F e).card = 2 := S.hSphere.edge_two_faces e he
  have hcard2 : (incidentFaces F {v₀.castSucc, Fin.last m}).card = 2 :=
    S.hSphere.edge_two_faces _ S.vw_mem_edges
  have heq : incidentFaces F e = incidentFaces F {v₀.castSucc, Fin.last m} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [S.incident_vw_eq] at heq
  have hfa_inc : ({v₀.castSucc, Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ∈ incidentFaces F e := by
    rw [heq]; simp
  have hfb_inc : ({v₀.castSucc, Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ∈ incidentFaces F e := by
    rw [heq]; simp
  have hsub_vw : e ⊆ {v₀.castSucc, Fin.last m} := by
    intro x hx
    have h1 := (Finset.mem_filter.mp hfa_inc).2 hx
    have h2 := (Finset.mem_filter.mp hfb_inc).2 hx
    simp only [mem_insert, mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · rcases h2 with h' | h' | h'
      · exact (S.hv_ne_a (Fin.castSucc_inj.mp h').symm).elim
      · exact (Fin.castSucc_ne_last a₀ h').elim
      · exact (S.ha_ne_b (Fin.castSucc_inj.mp h')).elim
  have hc2 : e.card = 2 := card_of_mem_edges he
  have hcp : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))).card = 2 :=
    Finset.card_pair (Fin.castSucc_ne_last v₀)
  exact hne (Finset.eq_of_subset_of_card_le hsub_vw (by omega))

/-- Exact characterization of `edges (contractFaces v₀ F)`. -/
theorem edges_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    edges (contractFaces v₀ F) =
      ((edges F).erase {v₀.castSucc, Fin.last m}).image (fun e => e.image (contractMap v₀)) := by
  ext e'
  simp only [mem_edges_iff, contractFaces, mem_image, mem_erase]
  constructor
  · rintro ⟨_, ⟨f₀, hf₀, rfl⟩, hsub, hcard⟩
    simp only [mem_filter] at hf₀
    have hinj : Set.InjOn (contractMap v₀) (f₀ : Set (Fin (m + 1))) := by
      by_cases hw : Fin.last m ∈ f₀
      · exact contractMap_injOn_not_v v₀ (fun hv => hf₀.2 ⟨hv, hw⟩)
      · exact contractMap_injOn_not_last v₀ hw
    let e₀ := f₀.filter (fun x => contractMap v₀ x ∈ e')
    have he₀_img : e₀.image (contractMap v₀) = e' := by
      ext y
      simp only [e₀, mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp (hsub hy)
        exact ⟨x, ⟨hxf, hy⟩, rfl⟩
    have he₀_sub : e₀ ⊆ f₀ := Finset.filter_subset _ _
    have he₀_card : e₀.card = 2 := by
      have := Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast he₀_sub))
      rw [he₀_img, hcard] at this
      exact this.symm
    have he₀_ne : e₀ ≠ {v₀.castSucc, Fin.last m} := by
      intro heq
      have hv : v₀.castSucc ∈ f₀ := he₀_sub (by rw [heq]; simp)
      have hw : Fin.last m ∈ f₀ := he₀_sub (by rw [heq]; simp)
      exact hf₀.2 ⟨hv, hw⟩
    exact ⟨e₀, ⟨he₀_ne, f₀, hf₀.1, he₀_sub, he₀_card⟩, he₀_img⟩
  · rintro ⟨e₀, ⟨hne, he₀⟩, rfl⟩
    obtain ⟨f₀, hf₀, hsub⟩ := S.exists_remFace_of_edge_ne_vw (mem_edges_iff.mpr he₀) hne
    have hf₀' := Finset.mem_filter.mp hf₀
    have hinj : Set.InjOn (contractMap v₀) (f₀ : Set (Fin (m + 1))) := by
      by_cases hw : Fin.last m ∈ f₀
      · exact contractMap_injOn_not_v v₀ (fun hv => hf₀'.2 ⟨hv, hw⟩)
      · exact contractMap_injOn_not_last v₀ hw
    obtain ⟨_, _, _, hc2⟩ := he₀
    refine ⟨f₀.image (contractMap v₀), ⟨f₀, hf₀, rfl⟩, Finset.image_subset_image hsub, ?_⟩
    rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hsub)), hc2]

/-- Edge count drops by exactly 3 under contraction: `E' = E - 3`. -/
theorem card_edges_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    (edges (contractFaces v₀ F)).card = (edges F).card - 3 := by
  rw [S.edges_contractFaces]
  let E_rem := (edges F).erase {v₀.castSucc, Fin.last m}
  let E_kept := (E_rem.erase {Fin.last m, a₀.castSucc}).erase {Fin.last m, b₀.castSucc}
  have hwa_ne_vw : ({Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ≠ {v₀.castSucc, Fin.last m} := by
    intro heq
    have hm : a₀.castSucc ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact S.hv_ne_a (Fin.castSucc_inj.mp h1).symm
    · exact Fin.castSucc_ne_last a₀ h2
  have hwb_ne_vw : ({Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ≠ {v₀.castSucc, Fin.last m} := by
    intro heq
    have hm : b₀.castSucc ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact S.hv_ne_b (Fin.castSucc_inj.mp h1).symm
    · exact Fin.castSucc_ne_last b₀ h2
  have hwb_ne_wa : ({Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ≠ {Fin.last m, a₀.castSucc} := by
    intro heq
    have hm : b₀.castSucc ∈ ({Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact Fin.castSucc_ne_last b₀ h1
    · exact S.ha_ne_b (Fin.castSucc_inj.mp h2).symm
  have hva_mem_kept : ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) ∈ E_kept := by
    have h1 : ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) ≠ {v₀.castSucc, Fin.last m} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last a₀ h'.symm
    have h2 : ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) ≠ {Fin.last m, a₀.castSucc} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last a₀ h'.symm
    have h3 : ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) ≠ {Fin.last m, b₀.castSucc} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last a₀ h'.symm
    exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, S.va_mem_edges⟩⟩⟩
  have hvb_mem_kept : ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ E_kept := by
    have h1 : ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ≠ {v₀.castSucc, Fin.last m} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last b₀ h'.symm
    have h2 : ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ≠ {Fin.last m, a₀.castSucc} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last b₀ h'.symm
    have h3 : ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ≠ {Fin.last m, b₀.castSucc} := by
      intro heq
      have hm : Fin.last m ∈ ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'
      · exact Fin.castSucc_ne_last v₀ h'.symm
      · exact Fin.castSucc_ne_last b₀ h'.symm
    exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, S.vb_mem_edges⟩⟩⟩
  have himg_eq : E_rem.image (fun e => e.image (contractMap v₀)) =
      E_kept.image (fun e => e.image (contractMap v₀)) := by
    apply le_antisymm
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
      by_cases h1 : e = {Fin.last m, a₀.castSucc}
      · subst h1
        refine Finset.mem_image.mpr ⟨{v₀.castSucc, a₀.castSucc}, hva_mem_kept, ?_⟩
        simp
      · by_cases h2 : e = {Fin.last m, b₀.castSucc}
        · subst h2
          refine Finset.mem_image.mpr ⟨{v₀.castSucc, b₀.castSucc}, hvb_mem_kept, ?_⟩
          simp
        · exact Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩, rfl⟩
    · exact Finset.image_subset_image ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hinj : Set.InjOn (fun e : Finset (Fin (m + 1)) => e.image (contractMap v₀))
      (E_kept : Set (Finset (Fin (m + 1)))) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, E_kept, E_rem, mem_erase] at he₁ he₂
    obtain ⟨h1wb, h1wa, h1vw, h1E⟩ := he₁
    obtain ⟨h2wb, h2wa, h2vw, h2E⟩ := he₂
    obtain ⟨x₁, y₁, hxy₁, rfl⟩ := Finset.card_eq_two.mp (card_of_mem_edges h1E)
    obtain ⟨x₂, y₂, hxy₂, rfl⟩ := Finset.card_eq_two.mp (card_of_mem_edges h2E)
    -- Helper: if `Fin.last m ∈ e` and `v₀.castSucc ∈ e'`, they share a common neighbor, impossible in `E_kept`!
    have no_cross : ∀ (u w : Fin (m + 1)),
        ({v₀.castSucc, u} : Finset (Fin (m + 1))) ∈ edges F →
        ({Fin.last m, w} : Finset (Fin (m + 1))) ∈ edges F →
        ({Fin.last m, w} : Finset (Fin (m + 1))) ≠ {Fin.last m, a₀.castSucc} →
        ({Fin.last m, w} : Finset (Fin (m + 1))) ≠ {Fin.last m, b₀.castSucc} →
        ({Fin.last m, w} : Finset (Fin (m + 1))) ≠ {v₀.castSucc, Fin.last m} →
        ({v₀.castSucc, u} : Finset (Fin (m + 1))).image (contractMap v₀) =
          ({Fin.last m, w} : Finset (Fin (m + 1))).image (contractMap v₀) → False := by
      intro u w hvu hww hne_a hne_b hne_vw hpair
      have hwu_ne : w ≠ Fin.last m := by
        have := card_of_mem_edges hww; intro h'; subst h'; simp at this
      have hvu_ne : u ≠ v₀.castSucc := by
        have := card_of_mem_edges hvu; intro h'; subst h'; simp at this
      have hw_ne_v : w ≠ v₀.castSucc := fun h' => hne_vw (by rw [h', Finset.pair_comm])
      have hu_ne_w : u ≠ Fin.last m := by
        -- if u = last, then image is {v₀}, whereas image of {last, w} has card 2!
        intro h'
        have h1 : ({v₀.castSucc, u} : Finset (Fin (m + 1))).image (contractMap v₀) = {v₀} := by
          rw [h', pair_image_contractMap, contractMap_castSucc, contractMap_last]; simp
        rw [h1, pair_image_contractMap, contractMap_last] at hpair
        have hm : contractMap v₀ w ∈ ({v₀} : Finset (Fin m)) := by rw [hpair]; simp
        simp only [mem_singleton] at hm
        rcases (contractMap_eq_iff v₀ w v₀.castSucc).mp (by simpa using hm) with h'' | ⟨h'', _⟩ | ⟨h'', _⟩
        · exact hw_ne_v h''
        · exact hw_ne_v h''
        · exact hwu_ne h''
      have hcm_eq : contractMap v₀ w = contractMap v₀ u := by
        have h1 : ({v₀.castSucc, u} : Finset (Fin (m + 1))).image (contractMap v₀) =
            {v₀, contractMap v₀ u} := by simp
        have hm : contractMap v₀ w ∈ ({v₀, contractMap v₀ u} : Finset (Fin m)) := by
          rw [← h1, hpair]
          exact Finset.mem_image_of_mem _ (by simp)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h'
        · exfalso
          rcases (contractMap_eq_iff v₀ w v₀.castSucc).mp (by simpa using h') with h'' | ⟨h'', _⟩ | ⟨h'', _⟩
          · exact hw_ne_v h''
          · exact hw_ne_v h''
          · exact hwu_ne h''
        · exact h'
      have hwu : w = u := by
        rcases (contractMap_eq_iff v₀ w u).mp hcm_eq with rfl | ⟨h', _⟩ | ⟨h', _⟩
        · rfl
        · exact (hw_ne_v h').elim
        · exact (hwu_ne h').elim
      subst hwu
      have hc := S.hcommon w
        ((mem_linkVerts_iff_edge S.hSphere v₀.castSucc w).mpr hvu)
        ((mem_linkVerts_iff_edge S.hSphere (Fin.last m) w).mpr hww)
      rcases hc with rfl | rfl
      · exact hne_a rfl
      · exact hne_b rfl
    -- Case split on whether `Fin.last m` belongs to `{x₁, y₁}` and `{x₂, y₂}`.
    by_cases h1w : Fin.last m ∈ ({x₁, y₁} : Finset (Fin (m + 1)))
    · have h1v : v₀.castSucc ∉ ({x₁, y₁} : Finset (Fin (m + 1))) := by
        intro hv
        apply h1vw
        have hsub : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ⊆ {x₁, y₁} := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hxy₁, Finset.card_pair (Fin.castSucc_ne_last v₀)])).symm
      by_cases h2w : Fin.last m ∈ ({x₂, y₂} : Finset (Fin (m + 1)))
      · have h2v : v₀.castSucc ∉ ({x₂, y₂} : Finset (Fin (m + 1))) := by
          intro hv
          apply h2vw
          have hsub : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ⊆ {x₂, y₂} := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hxy₂, Finset.card_pair (Fin.castSucc_ne_last v₀)])).symm
        ext z
        constructor
        · intro hz
          have hm : contractMap v₀ z ∈ ({x₂, y₂} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [← heq]; exact Finset.mem_image_of_mem _ hz
          obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hm
          rcases (contractMap_eq_iff v₀ u z).mp huz with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu
          · exact (h2v hu).elim
          · exact (h1v hz).elim
        · intro hz
          have hm : contractMap v₀ z ∈ ({x₁, y₁} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [heq]; exact Finset.mem_image_of_mem _ hz
          obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hm
          rcases (contractMap_eq_iff v₀ u z).mp huz with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu
          · exact (h1v hu).elim
          · exact (h2v hz).elim
      · exfalso
        -- `Fin.last m ∈ {x₁, y₁}` and `Fin.last m ∉ {x₂, y₂}` → `v₀.castSucc ∈ {x₂, y₂}`
        have h2v : v₀.castSucc ∈ ({x₂, y₂} : Finset (Fin (m + 1))) := by
          have hv0 : v₀ ∈ ({x₂, y₂} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [← heq]; exact Finset.mem_image.mpr ⟨Fin.last m, h1w, contractMap_last v₀⟩
          obtain ⟨u, hu, hu0⟩ := Finset.mem_image.mp hv0
          cases u using Fin.lastCases with
          | last => exact (h2w hu).elim
          | cast u' => rw [contractMap_castSucc] at hu0; subst hu0; exact hu
        have h1_pair : ∃ w, ({x₁, y₁} : Finset (Fin (m + 1))) = {Fin.last m, w} := by
          simp only [mem_insert, mem_singleton] at h1w
          rcases h1w with rfl | rfl
          · exact ⟨y₁, rfl⟩
          · exact ⟨x₁, Finset.pair_comm _ _⟩
        have h2_pair : ∃ u, ({x₂, y₂} : Finset (Fin (m + 1))) = {v₀.castSucc, u} := by
          simp only [mem_insert, mem_singleton] at h2v
          rcases h2v with rfl | rfl
          · exact ⟨y₂, rfl⟩
          · exact ⟨x₂, Finset.pair_comm _ _⟩
        obtain ⟨w, hw_eq⟩ := h1_pair
        obtain ⟨u, hu_eq⟩ := h2_pair
        rw [hw_eq] at h1E h1wa h1wb h1vw heq
        rw [hu_eq] at h2E heq
        exact no_cross u w h2E h1E h1wa h1wb h1vw heq.symm
    · by_cases h2w : Fin.last m ∈ ({x₂, y₂} : Finset (Fin (m + 1)))
      · exfalso
        have h1v : v₀.castSucc ∈ ({x₁, y₁} : Finset (Fin (m + 1))) := by
          have hv0 : v₀ ∈ ({x₁, y₁} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [heq]; exact Finset.mem_image.mpr ⟨Fin.last m, h2w, contractMap_last v₀⟩
          obtain ⟨u, hu, hu0⟩ := Finset.mem_image.mp hv0
          cases u using Fin.lastCases with
          | last => exact (h1w hu).elim
          | cast u' => rw [contractMap_castSucc] at hu0; subst hu0; exact hu
        have h2_pair : ∃ w, ({x₂, y₂} : Finset (Fin (m + 1))) = {Fin.last m, w} := by
          simp only [mem_insert, mem_singleton] at h2w
          rcases h2w with rfl | rfl
          · exact ⟨y₂, rfl⟩
          · exact ⟨x₂, Finset.pair_comm _ _⟩
        have h1_pair : ∃ u, ({x₁, y₁} : Finset (Fin (m + 1))) = {v₀.castSucc, u} := by
          simp only [mem_insert, mem_singleton] at h1v
          rcases h1v with rfl | rfl
          · exact ⟨y₁, rfl⟩
          · exact ⟨x₁, Finset.pair_comm _ _⟩
        obtain ⟨w, hw_eq⟩ := h2_pair
        obtain ⟨u, hu_eq⟩ := h1_pair
        rw [hw_eq] at h2E h2wa h2wb h2vw heq
        rw [hu_eq] at h1E heq
        exact no_cross u w h1E h2E h2wa h2wb h2vw heq
      · ext z
        constructor
        · intro hz
          have hm : contractMap v₀ z ∈ ({x₂, y₂} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [← heq]; exact Finset.mem_image_of_mem _ hz
          obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hm
          rcases (contractMap_eq_iff v₀ u z).mp huz with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hu
          · exact (h1w hz).elim
          · exact (h2w hu).elim
        · intro hz
          have hm : contractMap v₀ z ∈ ({x₁, y₁} : Finset (Fin (m + 1))).image (contractMap v₀) := by
            rw [heq]; exact Finset.mem_image_of_mem _ hz
          obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hm
          rcases (contractMap_eq_iff v₀ u z).mp huz with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hu
          · exact (h2w hz).elim
          · exact (h1w hu).elim
  rw [himg_eq, Finset.card_image_of_injOn hinj]
  have h1 : E_rem.card = (edges F).card - 1 := Finset.card_erase_of_mem S.vw_mem_edges
  have hwa_mem : ({Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ∈ E_rem :=
    Finset.mem_erase.mpr ⟨hwa_ne_vw, S.wa_mem_edges⟩
  have h2 : (E_rem.erase {Fin.last m, a₀.castSucc}).card = E_rem.card - 1 :=
    Finset.card_erase_of_mem hwa_mem
  have hwb_mem : ({Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ∈
      E_rem.erase {Fin.last m, a₀.castSucc} :=
    Finset.mem_erase.mpr ⟨hwb_ne_wa, Finset.mem_erase.mpr ⟨hwb_ne_vw, S.wb_mem_edges⟩⟩
  have h3 : E_kept.card = (E_rem.erase {Fin.last m, a₀.castSucc}).card - 1 :=
    Finset.card_erase_of_mem hwb_mem
  omega

/-- Euler's formula `V' - E' + F' = 2` holds for `contractFaces v₀ F`. -/
theorem euler_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    (m : ℤ) - ((edges (contractFaces v₀ F)).card : ℤ) + ((contractFaces v₀ F).card : ℤ) = 2 := by
  have hF := S.card_contractFaces
  have hE := S.card_edges_contractFaces
  have hF_int := S.hSphere.card_faces_int
  have hE_int := S.hSphere.card_edges_int
  have hm4 := S.hm4
  omega

/-- 1-skeleton connectivity is preserved under contraction. -/
theorem connected_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    ∀ u v : Fin m, Relation.ReflTransGen (adj (contractFaces v₀ F)) u v := by
  intro u v
  have hpath := S.hSphere.connected u.castSucc v.castSucc
  have hproj : ∀ x y : Fin (m + 1), Relation.ReflTransGen (adj F) x y →
      Relation.ReflTransGen (adj (contractFaces v₀ F)) (contractMap v₀ x) (contractMap v₀ y) := by
    intro x y hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hstep ih =>
      by_cases hvw : ({p, q} : Finset (Fin (m + 1))) = {v₀.castSucc, Fin.last m}
      · have hpq : contractMap v₀ p = contractMap v₀ q := by
          have hp_in : p ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by rw [← hvw]; simp
          have hq_in : q ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by rw [← hvw]; simp
          simp only [mem_insert, mem_singleton] at hp_in hq_in
          rcases hp_in with rfl | rfl <;> rcases hq_in with rfl | rfl <;> simp
        rwa [← hpq]
      · refine Relation.ReflTransGen.tail ih ?_
        unfold adj
        rw [S.edges_contractFaces]
        refine Finset.mem_image.mpr ⟨{p, q}, Finset.mem_erase.mpr ⟨hvw, hstep⟩, ?_⟩
        exact pair_image_contractMap v₀ p q
  simpa using hproj u.castSucc v.castSucc hpath

end Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.card_edges_contractFaces
#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.euler_contractFaces
#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.connected_contractFaces
