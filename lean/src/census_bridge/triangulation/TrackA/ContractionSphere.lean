import census_bridge.triangulation.TrackA.Contraction
import Mathlib.Tactic

/-!
# Track A: `contractFaces` preserves `SimplicialSphere`

Given a `ContractibleSetup F v₀ a₀ b₀` on `m + 1` vertices (`m ≥ 4`), proves that
`contractFaces v₀ F : Triangulation m` satisfies `SimplicialSphere m`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-- Normalized contractible-edge configuration: the contracted edge is `{v₀.castSucc, Fin.last m}`,
with common neighbors `a₀.castSucc` and `b₀.castSucc`. -/
structure ContractibleSetup {m : ℕ} (F : Triangulation (m + 1)) (v₀ a₀ b₀ : Fin m) : Prop where
  hm4 : 4 ≤ m
  hSphere : SimplicialSphere (m + 1) F
  hv_ne_a : v₀ ≠ a₀
  hv_ne_b : v₀ ≠ b₀
  ha_ne_b : a₀ ≠ b₀
  hfa : ({v₀.castSucc, Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ∈ F
  hfb : ({v₀.castSucc, Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) ∈ F
  hcommon : ∀ u : Fin (m + 1),
    u ∈ linkVerts F v₀.castSucc → u ∈ linkVerts F (Fin.last m) →
      u = a₀.castSucc ∨ u = b₀.castSucc

namespace ContractibleSetup

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

def remFaces (v₀ : Fin m) (F : Triangulation (m + 1)) : Triangulation (m + 1) :=
  F.filter (fun f => ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f))

lemma incident_vw_eq (S : ContractibleSetup F v₀ a₀ b₀) :
    incidentFaces F {v₀.castSucc, Fin.last m} =
      {{v₀.castSucc, Fin.last m, a₀.castSucc}, {v₀.castSucc, Fin.last m, b₀.castSucc}} := by
  have he : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ∈ edges F := by
    rw [mem_edges_iff]
    refine ⟨_, S.hfa, ?_, Finset.card_pair (Fin.castSucc_ne_last v₀)⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hcard : (incidentFaces F {v₀.castSucc, Fin.last m}).card = 2 := S.hSphere.edge_two_faces _ he
  have hne : ({v₀.castSucc, Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ≠
      {v₀.castSucc, Fin.last m, b₀.castSucc} := by
    intro heq
    have hm : a₀.castSucc ∈ ({v₀.castSucc, Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact S.hv_ne_a (Fin.castSucc_inj.mp h1).symm
    · exact Fin.castSucc_ne_last a₀ h2
    · exact S.ha_ne_b (Fin.castSucc_inj.mp h3)
  have hsub : ({{v₀.castSucc, Fin.last m, a₀.castSucc},
      {v₀.castSucc, Fin.last m, b₀.castSucc}} : Triangulation (m + 1)) ⊆
      incidentFaces F {v₀.castSucc, Fin.last m} := by
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    simp only [incidentFaces, mem_filter]
    rcases hf with rfl | rfl
    · refine ⟨S.hfa, fun x hx => ?_⟩; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    · refine ⟨S.hfb, fun x hx => ?_⟩; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)).symm

lemma mem_remFaces_iff (S : ContractibleSetup F v₀ a₀ b₀) (f : Finset (Fin (m + 1))) :
    f ∈ remFaces v₀ F ↔
      f ∈ F ∧ f ≠ {v₀.castSucc, Fin.last m, a₀.castSucc} ∧
        f ≠ {v₀.castSucc, Fin.last m, b₀.castSucc} := by
  have hinc := S.incident_vw_eq
  simp only [remFaces, mem_filter]
  constructor
  · rintro ⟨hf, hnot⟩
    refine ⟨hf, ?_, ?_⟩
    · intro rfl; exact hnot ⟨by simp, by simp⟩
    · intro rfl; exact hnot ⟨by simp, by simp⟩
  · rintro ⟨hf, h1, h2⟩
    refine ⟨hf, fun ⟨hv, hw⟩ => ?_⟩
    have hmem : f ∈ incidentFaces F {v₀.castSucc, Fin.last m} := by
      simp only [incidentFaces, mem_filter]
      refine ⟨hf, fun x hx => ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [hinc] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-- `f ↦ f.image (contractMap v₀)` is injective on `remFaces v₀ F`. -/
lemma image_injOn_remFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    Set.InjOn (fun f : Finset (Fin (m + 1)) => f.image (contractMap v₀))
      (remFaces v₀ F : Set (Finset (Fin (m + 1)))) := by
  intro f₁ hf₁ f₂ hf₂ heq
  dsimp only at heq
  have hm4 := S.hm4
  simp only [Finset.mem_coe, remFaces, mem_filter] at hf₁ hf₂
  by_cases h1w : Fin.last m ∈ f₁
  · have h1v : v₀.castSucc ∉ f₁ := fun hv => hf₁.2 ⟨hv, h1w⟩
    by_cases h2w : Fin.last m ∈ f₂
    · have h2v : v₀.castSucc ∉ f₂ := fun hv => hf₂.2 ⟨hv, h2w⟩
      ext x
      constructor
      · intro hx
        have hmx : contractMap v₀ x ∈ f₂.image (contractMap v₀) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmx
        rcases (contractMap_eq_iff v₀ y x).mp hyx with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hy
        · exact (h2v hy).elim
        · exact (h1v hx).elim
      · intro hx
        have hmx : contractMap v₀ x ∈ f₁.image (contractMap v₀) := by
          rw [heq]; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmx
        rcases (contractMap_eq_iff v₀ y x).mp hyx with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hy
        · exact (h1v hy).elim
        · exact (h2v hx).elim
    · -- `Fin.last m ∈ f₁` and `Fin.last m ∉ f₂`, so `v₀.castSucc ∈ f₂` and `f₁, f₂` share two
      -- common neighbors of `v₀.castSucc` and `Fin.last m`, forming a closed tetrahedron!
      exfalso
      have h2v : v₀.castSucc ∈ f₂ := by
        have hv0 : v₀ ∈ f₂.image (contractMap v₀) := by
          rw [← heq]; exact Finset.mem_image.mpr ⟨Fin.last m, h1w, contractMap_last v₀⟩
        obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp hv0
        cases y using Fin.lastCases with
        | last => exact (h2w hy).elim
        | cast y' =>
          rw [contractMap_castSucc] at hy0
          subst hy0; exact hy
      have hc1 : (f₁.erase (Fin.last m)).card = 2 := by
        rw [Finset.card_erase_of_mem h1w, S.hSphere.all_triangles f₁ hf₁.1]
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hc1
      have hx_in : x ∈ f₁.erase (Fin.last m) := by rw [hpair]; simp
      have hy_in : y ∈ f₁.erase (Fin.last m) := by rw [hpair]; simp
      have hxw : x ≠ Fin.last m := (Finset.mem_erase.mp hx_in).1
      have hyw : y ≠ Fin.last m := (Finset.mem_erase.mp hy_in).1
      have hxv : x ≠ v₀.castSucc := fun h' => h1v (h' ▸ Finset.mem_of_mem_erase hx_in)
      have hyv : y ≠ v₀.castSucc := fun h' => h1v (h' ▸ Finset.mem_of_mem_erase hy_in)
      have hx_f2 : x ∈ f₂ := by
        have hm : contractMap v₀ x ∈ f₂.image (contractMap v₀) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hx_in)
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hm
        rcases (contractMap_eq_iff v₀ z x).mp hzx with rfl | ⟨_, h'⟩ | ⟨h', _⟩
        · exact hz
        · exact (hxw h').elim
        · exact (h2w (h' ▸ hz)).elim
      have hy_f2 : y ∈ f₂ := by
        have hm : contractMap v₀ y ∈ f₂.image (contractMap v₀) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hy_in)
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hm
        rcases (contractMap_eq_iff v₀ z y).mp hzy with rfl | ⟨_, h'⟩ | ⟨h', _⟩
        · exact hz
        · exact (hyw h').elim
        · exact (h2w (h' ▸ hz)).elim
      have hxc : x = a₀.castSucc ∨ x = b₀.castSucc :=
        S.hcommon x
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₂, ⟨hf₂.1, h2v⟩, hxv, hx_f2⟩)
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₁, ⟨hf₁.1, h1w⟩, hxw, Finset.mem_of_mem_erase hx_in⟩)
      have hyc : y = a₀.castSucc ∨ y = b₀.castSucc :=
        S.hcommon y
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₂, ⟨hf₂.1, h2v⟩, hyv, hy_f2⟩)
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₁, ⟨hf₁.1, h1w⟩, hyw, Finset.mem_of_mem_erase hy_in⟩)
      have hf1_eq : f₁ = {Fin.last m, x, y} := by
        rw [← Finset.insert_erase h1w, hpair]
      have hf2_eq : f₂ = {v₀.castSucc, x, y} := by
        have hsub : ({v₀.castSucc, x, y} : Finset (Fin (m + 1))) ⊆ f₂ := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hc3 : ({v₀.castSucc, x, y} : Finset (Fin (m + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]), Finset.card_pair hxy]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles f₂ hf₂.1, hc3])).symm
      have hf_wab : ({Fin.last m, a₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
        rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl
        · exact (hxy rfl).elim
        · exact hf1_eq ▸ hf₁.1
        · convert hf1_eq ▸ hf₁.1 using 1; ext u; simp; tauto
        · exact (hxy rfl).elim
      have hf_vab : ({v₀.castSucc, a₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
        rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl
        · exact (hxy rfl).elim
        · exact hf2_eq ▸ hf₂.1
        · convert hf2_eq ▸ hf₂.1 using 1; ext u; simp; tauto
        · exact (hxy rfl).elim
      exact no_closed_tetrahedron (by omega : 5 ≤ m + 1) S.hSphere
        (Fin.castSucc_ne_last v₀)
        (fun h' => S.hv_ne_a (Fin.castSucc_inj.mp h'))
        (fun h' => S.hv_ne_b (Fin.castSucc_inj.mp h'))
        (Fin.castSucc_ne_last a₀).symm
        (Fin.castSucc_ne_last b₀).symm
        (fun h' => S.ha_ne_b (Fin.castSucc_inj.mp h'))
        S.hfa S.hfb hf_vab hf_wab
  · -- `Fin.last m ∉ f₁`
    by_cases h2w : Fin.last m ∈ f₂
    · -- Symmetric to the contradiction above: swap `f₁` and `f₂`
      exfalso
      have h2v : v₀.castSucc ∉ f₂ := fun hv => hf₂.2 ⟨hv, h2w⟩
      have h1v : v₀.castSucc ∈ f₁ := by
        have hv0 : v₀ ∈ f₁.image (contractMap v₀) := by
          rw [heq]; exact Finset.mem_image.mpr ⟨Fin.last m, h2w, contractMap_last v₀⟩
        obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp hv0
        cases y using Fin.lastCases with
        | last => exact (h1w hy).elim
        | cast y' => rw [contractMap_castSucc] at hy0; subst hy0; exact hy
      have hc2 : (f₂.erase (Fin.last m)).card = 2 := by
        rw [Finset.card_erase_of_mem h2w, S.hSphere.all_triangles f₂ hf₂.1]
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hc2
      have hx_in : x ∈ f₂.erase (Fin.last m) := by rw [hpair]; simp
      have hy_in : y ∈ f₂.erase (Fin.last m) := by rw [hpair]; simp
      have hxw : x ≠ Fin.last m := (Finset.mem_erase.mp hx_in).1
      have hyw : y ≠ Fin.last m := (Finset.mem_erase.mp hy_in).1
      have hxv : x ≠ v₀.castSucc := fun h' => h2v (h' ▸ Finset.mem_of_mem_erase hx_in)
      have hyv : y ≠ v₀.castSucc := fun h' => h2v (h' ▸ Finset.mem_of_mem_erase hy_in)
      have hx_f1 : x ∈ f₁ := by
        have hm : contractMap v₀ x ∈ f₁.image (contractMap v₀) := by
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hx_in)
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hm
        rcases (contractMap_eq_iff v₀ z x).mp hzx with rfl | ⟨_, h'⟩ | ⟨h', _⟩
        · exact hz
        · exact (hxw h').elim
        · exact (h1w (h' ▸ hz)).elim
      have hy_f1 : y ∈ f₁ := by
        have hm : contractMap v₀ y ∈ f₁.image (contractMap v₀) := by
          rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hy_in)
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hm
        rcases (contractMap_eq_iff v₀ z y).mp hzy with rfl | ⟨_, h'⟩ | ⟨h', _⟩
        · exact hz
        · exact (hyw h').elim
        · exact (h1w (h' ▸ hz)).elim
      have hxc : x = a₀.castSucc ∨ x = b₀.castSucc :=
        S.hcommon x
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₁, ⟨hf₁.1, h1v⟩, hxv, hx_f1⟩)
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₂, ⟨hf₂.1, h2w⟩, hxw, Finset.mem_of_mem_erase hx_in⟩)
      have hyc : y = a₀.castSucc ∨ y = b₀.castSucc :=
        S.hcommon y
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₁, ⟨hf₁.1, h1v⟩, hyv, hy_f1⟩)
          (by simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
              exact ⟨f₂, ⟨hf₂.1, h2w⟩, hyw, Finset.mem_of_mem_erase hy_in⟩)
      have hf2_eq : f₂ = {Fin.last m, x, y} := by rw [← Finset.insert_erase h2w, hpair]
      have hf1_eq : f₁ = {v₀.castSucc, x, y} := by
        have hsub : ({v₀.castSucc, x, y} : Finset (Fin (m + 1))) ⊆ f₁ := by
          intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hc3 : ({v₀.castSucc, x, y} : Finset (Fin (m + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]), Finset.card_pair hxy]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles f₁ hf₁.1, hc3])).symm
      have hf_wab : ({Fin.last m, a₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
        rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl
        · exact (hxy rfl).elim
        · exact hf2_eq ▸ hf₂.1
        · convert hf2_eq ▸ hf₂.1 using 1; ext u; simp; tauto
        · exact (hxy rfl).elim
      have hf_vab : ({v₀.castSucc, a₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
        rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl
        · exact (hxy rfl).elim
        · exact hf1_eq ▸ hf₁.1
        · convert hf1_eq ▸ hf₁.1 using 1; ext u; simp; tauto
        · exact (hxy rfl).elim
      exact no_closed_tetrahedron (by omega : 5 ≤ m + 1) S.hSphere
        (Fin.castSucc_ne_last v₀)
        (fun h' => S.hv_ne_a (Fin.castSucc_inj.mp h'))
        (fun h' => S.hv_ne_b (Fin.castSucc_inj.mp h'))
        (Fin.castSucc_ne_last a₀).symm
        (Fin.castSucc_ne_last b₀).symm
        (fun h' => S.ha_ne_b (Fin.castSucc_inj.mp h'))
        S.hfa S.hfb hf_vab hf_wab
    · -- Neither contains `Fin.last m`: `contractMap v₀` is injective on both!
      ext x
      constructor
      · intro hx
        have hmx : contractMap v₀ x ∈ f₂.image (contractMap v₀) := by
          rw [← heq]; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmx
        rcases (contractMap_eq_iff v₀ y x).mp hyx with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy
        · exact (h1w hx).elim
        · exact (h2w hy).elim
      · intro hx
        have hmx : contractMap v₀ x ∈ f₁.image (contractMap v₀) := by
          rw [heq]; exact Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmx
        rcases (contractMap_eq_iff v₀ y x).mp hyx with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy
        · exact (h2w hx).elim
        · exact (h1w hy).elim

lemma card_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    (contractFaces v₀ F).card = F.card - 2 := by
  change ((remFaces v₀ F).image (fun f => f.image (contractMap v₀))).card = F.card - 2
  rw [Finset.card_image_of_injOn S.image_injOn_remFaces]
  have hpart : (remFaces v₀ F).card + (incidentFaces F {v₀.castSucc, Fin.last m}).card = F.card := by
    have hdisj : Disjoint (remFaces v₀ F) (incidentFaces F {v₀.castSucc, Fin.last m}) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [remFaces, incidentFaces, mem_filter] at hf1 hf2
      exact hf1.2 ⟨hf2.2 (by simp), hf2.2 (by simp)⟩
    have hunion : remFaces v₀ F ∪ incidentFaces F {v₀.castSucc, Fin.last m} = F := by
      ext f
      simp only [mem_union, remFaces, incidentFaces, mem_filter]
      constructor
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
      · intro hf
        by_cases hvw : v₀.castSucc ∈ f ∧ Fin.last m ∈ f
        · right; refine ⟨hf, fun x hx => ?_⟩
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hvw.1; exact hvw.2]
        · left; exact ⟨hf, hvw⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hinc := S.incident_vw_eq
  have hne : ({v₀.castSucc, Fin.last m, a₀.castSucc} : Finset (Fin (m + 1))) ≠
      {v₀.castSucc, Fin.last m, b₀.castSucc} := by
    intro heq
    have hm : a₀.castSucc ∈ ({v₀.castSucc, Fin.last m, b₀.castSucc} : Finset (Fin (m + 1))) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact S.hv_ne_a (Fin.castSucc_inj.mp h1).symm
    · exact Fin.castSucc_ne_last a₀ h2
    · exact S.ha_ne_b (Fin.castSucc_inj.mp h3)
  rw [hinc, Finset.card_pair hne] at hpart
  omega

lemma all_triangles_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    ∀ f ∈ contractFaces v₀ F, f.card = 3 := by
  intro f hf
  obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
  simp only [mem_filter] at hf₀
  by_cases hw : Fin.last m ∈ f₀
  · have hv : v₀.castSucc ∉ f₀ := fun h' => hf₀.2 ⟨h', hw⟩
    rw [Finset.card_image_of_injOn (contractMap_injOn_not_v v₀ hv), S.hSphere.all_triangles f₀ hf₀.1]
  · rw [Finset.card_image_of_injOn (contractMap_injOn_not_last v₀ hw), S.hSphere.all_triangles f₀ hf₀.1]

end ContractibleSetup
end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.card_contractFaces
#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.all_triangles_contractFaces
