import census_bridge.triangulation.TrackA.JordanChord
import census_bridge.SmallLink
import Mathlib.Tactic

/-!
# Track A: Existence of a contractible edge (`V ≥ 5`)

Proves:
1. `SimplicialSphere.relabel`: `SimplicialSphere n` is invariant under vertex permutations.
2. `exists_degree_le_five`: Euler's formula forces a vertex `v` with link cycle length `3 ≤ d ≤ 5`.
3. `exists_contractible_edge`: using `no_crossing_chords` (for `d = 4, 5`) and `SmallLink.five_link`
   (for `d = 5`), there exists an edge `{v, w}` whose only common neighbors are the two link
   neighbors `a, b` of `w` in `v`'s link cycle.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-! ### 1. Permutation invariance of `SimplicialSphere` -/

lemma edges_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Triangulation n) :
    edges (relabel σ F) = (edges F).image (fun e => e.image σ) := by
  ext e
  simp only [mem_edges_iff, relabel, mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hsub, hcard⟩
    refine ⟨e.image σ.symm, ⟨f, hf, ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hsub hy)
      have : σ.symm y = z := by rw [← hzy]; exact σ.symm_apply_apply z
      rwa [this]
    · rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]
    · ext y; simp [Finset.mem_image]
  · rintro ⟨e₀, ⟨f, hf, hsub, hcard⟩, rfl⟩
    exact ⟨f.image σ, ⟨f, hf, rfl⟩, Finset.image_subset_image hsub,
      by rw [Finset.card_image_of_injective _ σ.injective, hcard]⟩

lemma incidentFaces_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Triangulation n)
    (e : Finset (Fin n)) :
    incidentFaces (relabel σ F) (e.image σ) =
      (incidentFaces F e).image (fun f => f.image σ) := by
  ext f
  simp only [incidentFaces, relabel, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨f₀, hf₀, rfl⟩, hsub⟩
    refine ⟨f₀, ⟨hf₀, ?_⟩, rfl⟩
    intro x hx
    have : σ x ∈ f₀.image σ := hsub (Finset.mem_image_of_mem _ hx)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
    exact (σ.injective hyx) ▸ hy
  · rintro ⟨f₀, ⟨hf₀, hsub⟩, rfl⟩
    exact ⟨⟨f₀, hf₀, rfl⟩, Finset.image_subset_image hsub⟩

lemma linkEdges_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Triangulation n) (v : Fin n) :
    linkEdges (relabel σ F) (σ v) = (linkEdges F v).image (fun e => e.image σ) := by
  ext e
  simp only [linkEdges, relabel, mem_image, mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨f₀, hf₀, rfl⟩, hv⟩, rfl⟩
    have hv₀ : v ∈ f₀ := by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hv
      exact (σ.injective hyx) ▸ hy
    refine ⟨f₀.erase v, ⟨f₀, ⟨hf₀, hv₀⟩, rfl⟩, ?_⟩
    exact Finset.image_erase σ.injective f₀ v
  · rintro ⟨_, ⟨f₀, ⟨hf₀, hv₀⟩, rfl⟩, rfl⟩
    refine ⟨f₀.image σ, ⟨⟨f₀, hf₀, rfl⟩, Finset.mem_image_of_mem _ hv₀⟩, ?_⟩
    exact (Finset.image_erase σ.injective f₀ v).symm

lemma image_injective_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun s : Finset (Fin n) => s.image σ) := by
  intro s₁ s₂ heq
  ext x
  have hx := Finset.ext_iff.mp heq (σ x)
  simp only [Finset.mem_image] at hx
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩
    exact (σ.injective hyx) ▸ hy
  · intro h
    obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩
    exact (σ.injective hyx) ▸ hy

theorem SimplicialSphere.relabel {n : ℕ} {F : Triangulation n}
    (h : SimplicialSphere n F) (σ : Equiv.Perm (Fin n)) :
    SimplicialSphere n (SphereTriang.relabel σ F) where
  all_triangles := by
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.card_image_of_injective _ σ.injective]
    exact h.all_triangles f₀ hf₀
  edge_two_faces := by
    intro e he
    rw [edges_relabel] at he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    rw [incidentFaces_relabel, Finset.card_image_of_injective _ (image_injective_perm σ)]
    exact h.edge_two_faces e₀ he₀
  link_single_cycle := by
    intro v
    obtain ⟨d, hd, c, hcv, hlink⟩ := h.link_single_cycle (σ.symm v)
    refine ⟨d, hd, c.trans σ.toEmbedding, ?_, ?_⟩
    · intro i
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      intro heq
      exact hcv i (σ.injective (by simpa using heq))
    · have hv : σ (σ.symm v) = v := σ.apply_symm_apply v
      rw [← hv, linkEdges_relabel, hlink]
      ext e
      simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [Finset.image_insert]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, by simp [Finset.image_insert]⟩
  connected := by
    intro u v
    have hpath := h.connected (σ.symm u) (σ.symm v)
    have hmap : ∀ a b : Fin n, Relation.ReflTransGen (adj F) a b →
        Relation.ReflTransGen (adj (SphereTriang.relabel σ F)) (σ a) (σ b) := by
      intro a b hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        unfold adj
        rw [edges_relabel]
        exact Finset.mem_image.mpr ⟨_, hstep, by simp [Finset.image_insert]⟩
    simpa using hmap _ _ hpath
  euler := by
    have hF : (SphereTriang.relabel σ F).card = F.card :=
      Finset.card_image_of_injective _ (image_injective_perm σ)
    have hE : (edges (SphereTriang.relabel σ F)).card = (edges F).card := by
      rw [edges_relabel, Finset.card_image_of_injective _ (image_injective_perm σ)]
    rw [hF, hE]
    exact h.euler

/-! ### 2. Degree counting and vertex of degree ≤ 5 -/

lemma mem_linkVerts_iff_edge {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (v u : Fin n) :
    u ∈ linkVerts F v ↔ ({v, u} : Finset (Fin n)) ∈ edges F := by
  constructor
  · intro hu
    simp only [linkVerts, mem_biUnion, mem_filter, mem_erase] at hu
    obtain ⟨f, ⟨hf, hvf⟩, huv, huf⟩ := hu
    rw [mem_edges_iff]
    refine ⟨f, hf, ?_, Finset.card_pair huv.symm⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro he
    obtain ⟨f, hf, hsub, hcard⟩ := mem_edges_iff.mp he
    have huv : u ≠ v := by
      intro heq; subst heq; simp at hcard
    simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
    exact ⟨f, ⟨hf, hsub (by simp)⟩, huv, hsub (by simp)⟩

lemma linkVerts_eq_image_cycle {n d : ℕ} {F : Triangulation n} {v : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n} (hcv : ∀ i : Fin d, c i ≠ v)
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n)))) :
    linkVerts F v = Finset.univ.image c := by
  ext u
  simp only [linkVerts, mem_biUnion, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨f, ⟨hf, hvf⟩, hu⟩
    have hfe : f.erase v ∈ linkEdges F v :=
      Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩, rfl⟩
    rw [hlink] at hfe
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hfe
    rw [← hi] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨nextFin (by omega) i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨linkFace (by omega) v c i, ⟨linkFace_mem hd hlink i, by simp [linkFace]⟩, ?_⟩
    simp [linkFace, hcv i]

lemma sum_linkVerts_card {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F) :
    ∑ v : Fin n, (linkVerts F v).card = 2 * (edges F).card := by
  let P : Finset (Fin n × Finset (Fin n)) :=
    (Finset.univ ×ˢ edges F).filter (fun p => p.1 ∈ p.2)
  have hL : P.card = ∑ v : Fin n, (linkVerts F v).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin n))) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨(mem_linkVerts_iff_edge h v u).mp hu, by simp⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hne1 : u₁ ≠ v := by
        have := card_of_mem_edges ((mem_linkVerts_iff_edge h v u₁).mp hu₁)
        intro h'; subst h'; simp at this
      have hm : u₁ ∈ ({v, u₂} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hm
      exact hm.resolve_left hne1
    · intro e he
      obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
      dsimp only at hve
      have hc2 : e.card = 2 := card_of_mem_edges heE
      have h1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hc2]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have he_eq : e = {v, u} := by rw [← Finset.insert_erase hve, hu]
      refine ⟨u, (mem_linkVerts_iff_edge h v u).mpr (he_eq ▸ heE), he_eq.symm⟩
  have hR : P.card = 2 * (edges F).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have h2 : ∀ e ∈ edges F, (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have : Finset.univ.filter (fun v : Fin n => v ∈ e) = e := by ext v; simp
      rw [this, card_of_mem_edges he]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every `SimplicialSphere n F` has a vertex of degree at most 5. -/
theorem exists_degree_le_five {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F) :
    ∃ v : Fin n, (linkVerts F v).card ≤ 5 := by
  apply Catalog.small_link (fun v => (linkVerts F v).card)
  have hs := sum_linkVerts_card h
  have he := h.card_edges_int
  omega

/-- Every `SimplicialSphere n F` has a contractible edge `{v, w}`: `w = c i` in `v`'s link cycle
`c`, and the only common neighbors of `v` and `w` are `c (prevFin i)` and `c (nextFin i)`. -/
theorem exists_contractible_edge {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F) :
    ∃ (v : Fin n) (d : ℕ) (hd : 3 ≤ d) (c : Fin d ↪ Fin n) (i : Fin d),
      (∀ k : Fin d, c k ≠ v) ∧
      linkEdges F v = Finset.univ.image (fun k : Fin d =>
        ({c k, c (nextFin (by omega) k)} : Finset (Fin n))) ∧
      (∀ u : Fin n, u ∈ linkVerts F v → u ∈ linkVerts F (c i) →
        u = c (prevFin (by omega) i) ∨ u = c (nextFin (by omega) i)) := by
  classical
  obtain ⟨v, hdeg⟩ := exists_degree_le_five h
  obtain ⟨d, hd, c, hcv, hlink⟩ := h.link_single_cycle v
  have hlv : linkVerts F v = Finset.univ.image c := linkVerts_eq_image_cycle hd hcv hlink
  have hd_eq : (linkVerts F v).card = d := by
    rw [hlv, Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin]
  have hd5 : d ≤ 5 := by omega
  have hcases : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- Case d = 3: every link vertex `c 0` has only `c 1` and `c 2` as other link vertices.
    refine ⟨v, 3, le_rfl, c, 0, hcv, hlink, ?_⟩
    intro u huv huw
    rw [hlv] at huv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huv
    have hne : c k ≠ c 0 := by
      have hed := (mem_linkVerts_iff_edge h (c 0) (c k)).mp huw
      have hc2 := card_of_mem_edges hed
      intro heq; rw [heq] at hc2; simp at hc2
    fin_cases k
    · exact (hne rfl).elim
    · right; rfl
    · left; rfl
  · -- Case d = 4: by `no_crossing_chords`, not both `{c 0, c 2}` and `{c 1, c 3}` are edges.
    by_cases h02 : ({c 0, c 2} : Finset (Fin n)) ∈ edges F
    · have h13 : ({c 1, c 3} : Finset (Fin n)) ∉ edges F := fun h' =>
        no_crossing_chords h (by decide) hcv hlink
          (show (0 : Fin 4).val < (1 : Fin 4).val by decide)
          (show (1 : Fin 4).val < (2 : Fin 4).val by decide)
          (show (2 : Fin 4).val < (3 : Fin 4).val by decide) h02 h'
      refine ⟨v, 4, by decide, c, 1, hcv, hlink, ?_⟩
      intro u huv huw
      rw [hlv] at huv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huv
      have hed := (mem_linkVerts_iff_edge h (c 1) (c k)).mp huw
      fin_cases k
      · left; rfl
      · exfalso; have hc2 := card_of_mem_edges hed; simp at hc2
      · right; rfl
      · exact (h13 hed).elim
    · refine ⟨v, 4, by decide, c, 0, hcv, hlink, ?_⟩
      intro u huv huw
      rw [hlv] at huv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huv
      have hed := (mem_linkVerts_iff_edge h (c 0) (c k)).mp huw
      fin_cases k
      · exfalso; have hc2 := card_of_mem_edges hed; simp at hc2
      · right; rfl
      · exact (h02 hed).elim
      · left; rfl
  · -- Case d = 5: apply `no_crossing_chords` + `Catalog.five_link`.
    let hasDiag : Fin 5 → Bool := fun k => decide (({c k, c (k + 2)} : Finset (Fin n)) ∈ edges F)
    have hnc : ∀ k : Fin 5, hasDiag k = true → hasDiag (k + 1) = false := by
      intro k hk
      simp only [hasDiag, decide_eq_true_eq] at hk
      simp only [hasDiag, decide_eq_false_iff_not]
      intro hk1
      fin_cases k
      · exact no_crossing_chords h (by decide) hcv hlink
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 3) (by decide) (by decide) (by decide) hk hk1
      · exact no_crossing_chords h (by decide) hcv hlink
          (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4) (by decide) (by decide) (by decide) hk hk1
      · have hk1' : ({c 0, c 3} : Finset (Fin n)) ∈ edges F := by
          simpa [Finset.pair_comm] using hk1
        exact no_crossing_chords h (by decide) hcv hlink
          (i₁ := 0) (i₂ := 2) (i₃ := 3) (i₄ := 4) (by decide) (by decide) (by decide) hk1' hk
      · have hk' : ({c 0, c 3} : Finset (Fin n)) ∈ edges F := by
          simpa [Finset.pair_comm] using hk
        have hk1' : ({c 1, c 4} : Finset (Fin n)) ∈ edges F := by
          simpa [Finset.pair_comm] using hk1
        exact no_crossing_chords h (by decide) hcv hlink
          (i₁ := 0) (i₂ := 1) (i₃ := 3) (i₄ := 4) (by decide) (by decide) (by decide) hk' hk1'
      · have hk' : ({c 1, c 4} : Finset (Fin n)) ∈ edges F := by
          simpa [Finset.pair_comm] using hk
        exact no_crossing_chords h (by decide) hcv hlink
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 4) (by decide) (by decide) (by decide) hk1 hk'
    obtain ⟨i, hi0, hi3⟩ := Catalog.five_link hasDiag hnc
    simp only [hasDiag, decide_eq_false_iff_not] at hi0 hi3
    refine ⟨v, 5, by decide, c, i, hcv, hlink, ?_⟩
    intro u huv huw
    rw [hlv] at huv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huv
    have hed := (mem_linkVerts_iff_edge h (c i) (c k)).mp huw
    have hprev_eq : prevFin (by decide : 0 < 5) i = i + 4 := by fin_cases i <;> decide
    have hnext_eq : nextFin (by decide : 0 < 5) i = i + 1 := by fin_cases i <;> decide
    rw [hprev_eq, hnext_eq]
    have hdiff : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 := by
      fin_cases i <;> fin_cases k <;> decide
    rcases hdiff with rfl | rfl | rfl | rfl | rfl
    · exfalso; have hc2 := card_of_mem_edges hed; simp at hc2
    · right; rfl
    · exact (hi0 hed).elim
    · exfalso
      have hi3' : ({c i, c (i + 3)} : Finset (Fin n)) ∉ edges F := by
        have hadd : i + 3 + 2 = i := by fin_cases i <;> decide
        rw [hadd, Finset.pair_comm] at hi3
        exact hi3
      exact hi3' hed
    · left; rfl

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.SimplicialSphere.relabel
#print axioms Thomson.DelaunayHandoff.SphereTriang.exists_degree_le_five
#print axioms Thomson.DelaunayHandoff.SphereTriang.exists_contractible_edge

