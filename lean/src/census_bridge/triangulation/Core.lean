import census_bridge.FaceRelabel
import census_bridge.CatalogDegreeTable
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-- A finite simplicial face complex on `Fin n`, represented as a duplicate-free set of
vertex subsets. -/
abbrev Triangulation (n : ℕ) := Finset (Finset (Fin n))

/-- The set of all 2-element edges contained in faces of `F`. -/
def edges {n : ℕ} (F : Triangulation n) : Finset (Finset (Fin n)) :=
  F.biUnion (fun f => f.powersetCard 2)

/-- The set of faces of `F` containing a given subset `e`. -/
def incidentFaces {n : ℕ} (F : Triangulation n) (e : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun f => e ⊆ f)

/-- The link vertices of `v` in `F`: all vertices sharing a face with `v`, excluding `v`. -/
def linkVerts {n : ℕ} (F : Triangulation n) (v : Fin n) : Finset (Fin n) :=
  (F.filter (fun f => v ∈ f)).biUnion (fun f => f.erase v)

/-- The link edges of `v` in `F`: opposite pairs `f.erase v` for faces `f ∈ F` containing `v`. -/
def linkEdges {n : ℕ} (F : Triangulation n) (v : Fin n) : Finset (Finset (Fin n)) :=
  (F.filter (fun f => v ∈ f)).image (fun f => f.erase v)

/-- Condition 3: the link of vertex `v` is a single simple cycle of length `d ≥ 3`. -/
def IsSingleCycle {n : ℕ} (F : Triangulation n) (v : Fin n) : Prop :=
  ∃ (d : ℕ) (hd : 3 ≤ d) (c : Fin d ↪ Fin n),
    (∀ i : Fin d, c i ≠ v) ∧
    linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)))

/-- 1-skeleton adjacency relation on `Fin n`. -/
def adj {n : ℕ} (F : Triangulation n) (u v : Fin n) : Prop :=
  ({u, v} : Finset (Fin n)) ∈ edges F

/-- Standard combinatorial 2-sphere triangulation on `n` labelled vertices (Conditions 1–4):
1. Every face is a 3-element subset (duplicate-free triangle of 3 distinct vertices).
2. Every edge belongs to exactly 2 faces.
3. The link of every vertex is a single simple cycle.
4. The 1-skeleton is connected and satisfies Euler's formula `V - E + F = 2`. -/
structure SimplicialSphere (n : ℕ) (F : Triangulation n) : Prop where
  all_triangles : ∀ f ∈ F, f.card = 3
  edge_two_faces : ∀ e ∈ edges F, (incidentFaces F e).card = 2
  link_single_cycle : ∀ v : Fin n, IsSingleCycle F v
  connected : ∀ u v : Fin n, Relation.ReflTransGen (adj F) u v
  euler : (n : ℤ) - ((edges F).card : ℤ) + (F.card : ℤ) = 2

lemma mem_edges_iff {n : ℕ} {F : Triangulation n} {e : Finset (Fin n)} :
    e ∈ edges F ↔ ∃ f ∈ F, e ⊆ f ∧ e.card = 2 := by
  simp [edges, mem_biUnion, mem_powersetCard]

lemma card_of_mem_edges {n : ℕ} {F : Triangulation n} {e : Finset (Fin n)}
    (he : e ∈ edges F) : e.card = 2 := by
  obtain ⟨_, _, _, hc⟩ := mem_edges_iff.mp he
  exact hc

/-- Double counting edge–face incidences: `3 * F = 2 * E`. -/
theorem SimplicialSphere.double_counting {n : ℕ} {F : Triangulation n}
    (h : SimplicialSphere n F) :
    3 * F.card = 2 * (edges F).card := by
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (F ×ˢ edges F).filter (fun p => p.2 ⊆ p.1)
  have hL : S.card = 3 * F.card := by
    have h1 : S.card = ∑ f ∈ F, ((edges F).filter (fun e => e ⊆ f)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have h2 : ∀ f ∈ F, ((edges F).filter (fun e => e ⊆ f)).card = 3 := by
      intro f hf
      have heq : (edges F).filter (fun e => e ⊆ f) = f.powersetCard 2 := by
        ext e
        simp only [mem_filter, mem_powersetCard, mem_edges_iff]
        constructor
        · rintro ⟨⟨_, _, _, hc⟩, hsub⟩
          exact ⟨hsub, hc⟩
        · rintro ⟨hsub, hc⟩
          exact ⟨⟨f, hf, hsub, hc⟩, hsub⟩
      rw [heq, Finset.card_powersetCard, h.all_triangles f hf]
      decide
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : S.card = 2 * (edges F).card := by
    have h1 : S.card = ∑ e ∈ edges F, (incidentFaces F e).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [incidentFaces, Finset.card_filter]
    rw [h1]
    have h2 : ∀ e ∈ edges F, (incidentFaces F e).card = 2 := h.edge_two_faces
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

theorem SimplicialSphere.card_faces_int {n : ℕ} {F : Triangulation n}
    (h : SimplicialSphere n F) :
    (F.card : ℤ) = 2 * (n : ℤ) - 4 := by
  have hdc : (3 : ℤ) * F.card = 2 * (edges F).card := by exact_mod_cast h.double_counting
  have heu := h.euler
  linarith

theorem SimplicialSphere.card_edges_int {n : ℕ} {F : Triangulation n}
    (h : SimplicialSphere n F) :
    ((edges F).card : ℤ) = 3 * (n : ℤ) - 6 := by
  have hdc : (3 : ℤ) * F.card = 2 * (edges F).card := by exact_mod_cast h.double_counting
  have heu := h.euler
  linarith

theorem SimplicialSphere.n11_counts {F : Triangulation 11}
    (h : SimplicialSphere 11 F) :
    F.card = 18 ∧ (edges F).card = 27 := by
  have hf := h.card_faces_int
  have he := h.card_edges_int
  omega

/-- Vertex relabeling of a triangulation by a permutation `σ : Equiv.Perm (Fin n)`. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Triangulation n) : Triangulation n :=
  F.image (fun f => f.image σ)

/-- Combinatorial isomorphism of two triangulations on `Fin n`. -/
def Isomorphic {n : ℕ} (F G : Triangulation n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), relabel σ F = G

lemma relabel_id {n : ℕ} (F : Triangulation n) :
    relabel (Equiv.refl (Fin n)) F = F := by
  ext f
  simp [relabel]

lemma relabel_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (F : Triangulation n) :
    relabel σ (relabel τ F) = relabel (τ.trans σ) F := by
  simp only [relabel, Finset.image_image]
  congr 1
  funext f
  exact Finset.image_image

lemma relabel_symm_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : Triangulation n) :
    relabel σ.symm (relabel σ F) = F := by
  rw [relabel_comp, Equiv.self_trans_symm, relabel_id]

/-! ### Bridge to `RegisteredCell`, `FaceRelabel`, and `CatalogDegreeTable` -/

open ThreePhysicalGraphs FaceRelabel

/-- Convert an ordered triple `Face := Fin 11 × Fin 11 × Fin 11` to its 3-element vertex set. -/
def faceToFinset (f : Face) : Finset (Fin 11) :=
  {f.1, f.2.1, f.2.2}

/-- Convert a `List Face` to a `Triangulation 11`. -/
def listToTriangulation (fs : List Face) : Triangulation 11 :=
  (fs.map faceToFinset).toFinset

/-- Concrete `Triangulates` predicate compatible with `RegisteredCell.geom`. -/
def Triangulates (_p : Configuration 11) (fs : List Face) : Prop :=
  (fs.map faceToFinset).Nodup ∧ SimplicialSphere 11 (listToTriangulation fs)

private lemma mem_faceToFinset_iff (f : Face) (x : Fin 11) :
    x ∈ faceToFinset f ↔ ∃ i : Fin 3, corner f i = x := by
  simp only [faceToFinset, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [corner]

private lemma corner_injective_of_card_three {f : Face} (hc : (faceToFinset f).card = 3) :
    Function.Injective (corner f) := by
  have h1 : f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
    by_contra h
    push Not at h
    have hle : (faceToFinset f).card ≤ 2 := by
      by_cases h12 : f.1 = f.2.1
      · have : faceToFinset f = {f.2.1, f.2.2} := by
          ext x; simp [faceToFinset, h12]
        rw [this]
        exact Finset.card_le_two
      · by_cases h13 : f.1 = f.2.2
        · have : faceToFinset f = {f.2.1, f.2.2} := by
            ext x; simp [faceToFinset, h13, or_comm]
          rw [this]
          exact Finset.card_le_two
        · have h23 : f.2.1 = f.2.2 := h h12 h13
          have : faceToFinset f = {f.1, f.2.2} := by
            ext x; simp [faceToFinset, h23]
          rw [this]
          exact Finset.card_le_two
    omega
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [corner]

/-- If two duplicate-free triangle lists have isomorphic `Triangulation 11` images under `σ`,
then they satisfy `FaceRelabel.Matches src dst σ`. -/
theorem matches_of_relabel {src dst : List Face} {σ : Equiv.Perm (Fin 11)}
    (hsrc : (src.map faceToFinset).Nodup)
    (hdst : (dst.map faceToFinset).Nodup)
    (hcard : ∀ f ∈ dst, (faceToFinset f).card = 3)
    (hrel : relabel σ (listToTriangulation dst) = listToTriangulation src) :
    Nonempty (Matches src dst σ) := by
  classical
  have hsrc_inj : ∀ f₁ ∈ src, ∀ f₂ ∈ src, faceToFinset f₁ = faceToFinset f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    rw [List.nodup_map_iff_inj_on hsrc.of_map] at hsrc
    exact hsrc f₁ hf₁ f₂ hf₂ heq
  have hdst_inj : ∀ f₁ ∈ dst, ∀ f₂ ∈ dst, faceToFinset f₁ = faceToFinset f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    rw [List.nodup_map_iff_inj_on hdst.of_map] at hdst
    exact hdst f₁ hf₁ f₂ hf₂ heq
  have fwd_ex : ∀ f : {f // f ∈ dst}, ∃ g : {g // g ∈ src},
      (faceToFinset f.val).image σ = faceToFinset g.val := by
    intro f
    have hmem : (faceToFinset f.val).image σ ∈ listToTriangulation src := by
      rw [← hrel]
      exact Finset.mem_image_of_mem _
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨f.val, f.property, rfl⟩))
    simp only [listToTriangulation, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨g, hg, heq⟩ := hmem
    exact ⟨⟨g, hg⟩, heq.symm⟩
  have bwd_ex : ∀ g : {g // g ∈ src}, ∃ f : {f // f ∈ dst},
      (faceToFinset f.val).image σ = faceToFinset g.val := by
    intro g
    have hmem : faceToFinset g.val ∈ relabel σ (listToTriangulation dst) := by
      rw [hrel]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g.val, g.property, rfl⟩)
    simp only [relabel, mem_image, listToTriangulation, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨_, ⟨f, hf, rfl⟩, heq⟩ := hmem
    exact ⟨⟨f, hf⟩, heq⟩
  choose toSrc htoSrc using fwd_ex
  choose toDst htoDst using bwd_ex
  have hleft : Function.LeftInverse toDst toSrc := by
    intro f
    apply Subtype.ext
    apply hdst_inj _ (toDst (toSrc f)).property _ f.property
    have h1 := (htoDst (toSrc f)).trans (htoSrc f).symm
    ext x
    have hx := Finset.ext_iff.mp h1 (σ x)
    simp only [mem_image] at hx
    constructor
    · intro h
      obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩
      exact (σ.injective hyx) ▸ hy
    · intro h
      obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩
      exact (σ.injective hyx) ▸ hy
  have hright : Function.RightInverse toDst toSrc := by
    intro g
    apply Subtype.ext
    apply hsrc_inj _ (toSrc (toDst g)).property _ g.property
    exact (htoSrc (toDst g)).symm.trans (htoDst g)
  refine ⟨⟨⟨toSrc, toDst, hleft, hright⟩, ?_⟩⟩
  intro f
  have heq : (faceToFinset f.val).image σ = faceToFinset (toSrc f).val := htoSrc f
  have hcf : (faceToFinset f.val).card = 3 := hcard f.val f.property
  have hcg : (faceToFinset (toSrc f).val).card = 3 := by
    rw [← heq, Finset.card_image_of_injective _ σ.injective, hcf]
  have hinj_f : Function.Injective (corner f.val) := corner_injective_of_card_three hcf
  have hinj_g : Function.Injective (corner (toSrc f).val) := corner_injective_of_card_three hcg
  have hex : ∀ i : Fin 3, ∃ j : Fin 3, σ (corner f.val i) = corner (toSrc f).val j := by
    intro i
    have hmem : σ (corner f.val i) ∈ faceToFinset (toSrc f).val := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ ((mem_faceToFinset_iff f.val _).mpr ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := (mem_faceToFinset_iff (toSrc f).val _).mp hmem
    exact ⟨j, hj.symm⟩
  choose τ hτ using hex
  have hτ_inj : Function.Injective τ := by
    intro i₁ i₂ h
    apply hinj_f
    apply σ.injective
    rw [hτ i₁, hτ i₂, h]
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), hτ⟩

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.SimplicialSphere.double_counting
#print axioms Thomson.DelaunayHandoff.SphereTriang.SimplicialSphere.n11_counts
#print axioms Thomson.DelaunayHandoff.SphereTriang.matches_of_relabel
