import census_bridge.triangulation.TrackB.EdgeIncidence
import Mathlib.Tactic

/-!
# Track B, Step 4: Vertex Link Single Cycle (Condition 3) & 1-Skeleton Connectivity

Given `p : Configuration 11` on `S²` with `NoCollisions p` and `closedBall 0 c ⊆ hull p` (`0 < c`):
1. Proves `vertex_in_some_facet` and `link_two_regular`: every vertex `u ∈ linkVerts F v` has
   exact degree 2 in `linkEdges F v`, giving `3 ≤ (linkVerts F v).card` and
   `(linkEdges F v).card = (linkVerts F v).card`.
2. Constructs the 2D vertex-figure projection `q_v(u)` in `(p v)⊥` and its unit direction `d_v(u) ∈ S¹`.
   Proves `q_v(u) ≠ 0` and `d_v` is injective on `linkVerts F v`.
3. Orders `linkVerts F v` cyclically around `S¹` via stereographic projection from `d_v(u₀) = (1, 0)`.
4. Proves every link edge `{a, b} ∈ linkEdges F v` is adjacent in this cyclic order, hence
   `linkEdges F v = cycleEdges c` (`hullFaces_link_single_cycle`).
5. Proves 1-skeleton connectivity (`hullFaces_connected`) by greedy ascent along `u ↦ dot (p target) (p u)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

/-! ### 1. Every vertex lies in some face, and `linkEdges F v` is 2-regular -/

/-- Every vertex `v : Fin 11` belongs to some facet `S` (`IsFacet p S`). -/
lemma vertex_in_some_facet {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (v : Fin 11) :
    ∃ S : Finset (Fin 11), IsFacet p S ∧ v ∈ S := by
  have hnv : dot (p v) (p v) = 1 := dot_self_eq_one hs v
  have hle : ∀ i : Fin 11, dot (p v) (p i) ≤ 1 := by
    intro i
    by_cases hiv : i = v
    · rw [hiv, hnv]
    · exact (unit_dot_lt_one_of_ne hnv (dot_self_eq_one hs i) (hnc v i (Ne.symm hiv))).le
  have hA : ∀ i : Fin 11, i ∈ ({v} : Finset (Fin 11)) ↔ dot (p v) (p i) = 1 := by
    intro i; simp only [mem_singleton]
    constructor
    · rintro rfl; exact hnv
    · intro heq
      by_contra hne
      have hlt := unit_dot_lt_one_of_ne hnv (dot_self_eq_one hs i) (hnc v i (Ne.symm hne))
      linarith
  obtain ⟨S, hFS, hsub⟩ :=
    exists_facet_superset_of_support hnc hc hball hnv hle hA ⟨v, mem_singleton_self v⟩
  exact ⟨S, hFS, hsub (mem_singleton_self v)⟩

/-- Every vertex `v ∈ S` of a facet `S` belongs to at least one fan face `f ∈ facetFan p S hF`. -/
lemma vertex_in_facetFan {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S)
    {v : Fin 11} (hv : v ∈ S) :
    ∃ f ∈ facetFan p S hF, v ∈ faceToFinset f := by
  set v₀ := facetBase S hF
  set L := facetRest p S hF
  have hm : 2 ≤ L.length := by rw [facetRest_length hF]; have := hF.1; omega
  have hfan_mem : ∀ f, f ∈ facetFan p S hF ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), f = (v₀, L[i], L[i + 1]) :=
    fun _ => mem_fanFromBase_iff
  by_cases hv0 : v = v₀
  · subst hv0
    exact ⟨(v₀, L[0], L[1]), (hfan_mem _).mpr ⟨0, by omega, rfl⟩, by simp [faceToFinset]⟩
  · have hvL : v ∈ L := (mem_facetRest hF).mpr ⟨hv, hv0⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvL
    by_cases hi1 : i + 1 < L.length
    · exact ⟨(v₀, L[i], L[i + 1]), (hfan_mem _).mpr ⟨i, hi1, rfl⟩, by simp [faceToFinset]⟩
    · have him1 : i - 1 + 1 < L.length := by omega
      have heq : i - 1 + 1 = i := by omega
      refine ⟨(v₀, L[i - 1], L[i]), (hfan_mem _).mpr ⟨i - 1, him1, by simp only [heq]⟩,
        by simp [faceToFinset]⟩

/-- For every `v : Fin 11`, every `u ∈ linkVerts F v` lies in exact 2 link edges of `v`,
so `3 ≤ (linkVerts F v).card` and `(linkEdges F v).card = (linkVerts F v).card`. -/
lemma link_two_regular {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (v : Fin 11) :
    let F := listToTriangulation (hullFaces p)
    (∀ u ∈ linkVerts F v, ((linkEdges F v).filter (fun e => u ∈ e)).card = 2) ∧
    (∀ e ∈ linkEdges F v, e.card = 2 ∧ v ∉ e ∧ e ⊆ linkVerts F v) ∧
    3 ≤ (linkVerts F v).card ∧
    (linkEdges F v).card = (linkVerts F v).card := by
  set F := listToTriangulation (hullFaces p)
  have hall3 : ∀ t ∈ F, t.card = 3 := hullFaces_all_triangles
  have hedge2 : ∀ e ∈ edges F, (incidentFaces F e).card = 2 :=
    hullFaces_edge_two_faces hs hnc hc hball
  -- Basic properties of `linkEdges F v`
  have hle_props : ∀ e ∈ linkEdges F v, e.card = 2 ∧ v ∉ e ∧ e ⊆ linkVerts F v := by
    intro e he
    simp only [linkEdges, mem_image, mem_filter] at he
    obtain ⟨t, ⟨htF, hvt⟩, rfl⟩ := he
    refine ⟨?_, Finset.notMem_erase v t, ?_⟩
    · rw [Finset.card_erase_of_mem hvt, hall3 t htF]
    · intro x hx
      simp only [linkVerts, mem_biUnion, mem_filter]
      exact ⟨t, ⟨htF, hvt⟩, hx⟩
  -- Degree of every `u ∈ linkVerts F v` is 2
  have hdeg2 : ∀ u ∈ linkVerts F v, ((linkEdges F v).filter (fun e => u ∈ e)).card = 2 := by
    intro u hu
    simp only [linkVerts, mem_biUnion, mem_filter] at hu
    obtain ⟨t₀, ⟨ht₀F, hvt₀⟩, hut₀⟩ := hu
    have huv : u ≠ v := (mem_erase.mp hut₀).1
    have hvu_edge : ({v, u} : Finset (Fin 11)) ∈ edges F := by
      rw [mem_edges_iff]
      refine ⟨t₀, ht₀F, ?_, Finset.card_pair huv.symm⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hvt₀
      · exact (mem_erase.mp hut₀).2
    have hinc2 : (incidentFaces F {v, u}).card = 2 := hedge2 {v, u} hvu_edge
    -- `t ↦ t.erase v` maps `incidentFaces F {v, u}` bijectively onto `(linkEdges F v).filter (u ∈ ·)`.
    have hbij : (linkEdges F v).filter (fun e => u ∈ e) =
        (incidentFaces F {v, u}).image (fun t => t.erase v) := by
      ext e
      simp only [mem_filter, linkEdges, mem_image, incidentFaces]
      constructor
      · rintro ⟨⟨t, ⟨htF, hvt⟩, rfl⟩, hue⟩
        refine ⟨t, ⟨htF, ?_⟩, rfl⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hvt
        · exact (mem_erase.mp hue).2
      · rintro ⟨t, ⟨htF, hsub⟩, rfl⟩
        have hvt : v ∈ t := hsub (by simp)
        have hut : u ∈ t := hsub (by simp)
        exact ⟨⟨t, ⟨htF, hvt⟩, rfl⟩, mem_erase.mpr ⟨huv, hut⟩⟩
    rw [hbij, Finset.card_image_of_injOn]
    · exact hinc2
    · intro t₁ ht₁ t₂ ht₂ heq
      have hv₁ : v ∈ t₁ := (mem_filter.mp ht₁).2 (by simp)
      have hv₂ : v ∈ t₂ := (mem_filter.mp ht₂).2 (by simp)
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂]
      exact congrArg (insert v) heq
  -- Nonemptiness of `linkVerts F v`, hence `3 ≤ (linkVerts F v).card`
  have hcard3 : 3 ≤ (linkVerts F v).card := by
    obtain ⟨S, hFS, hvS⟩ := vertex_in_some_facet hs hnc hc hball v
    obtain ⟨f, hfS, hvf⟩ := vertex_in_facetFan hFS hvS
    have htF : faceToFinset f ∈ F :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, (mem_hullFaces_iff p f).mpr ⟨S, hFS, hfS⟩, rfl⟩)
    have hcard_er : ((faceToFinset f).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvf, hall3 _ htF]
    obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (by omega : 0 < ((faceToFinset f).erase v).card)
    have hu_lv : u ∈ linkVerts F v := by
      simp only [linkVerts, mem_biUnion, mem_filter]
      exact ⟨faceToFinset f, ⟨htF, hvf⟩, hu_er⟩
    have hdeg_u := hdeg2 u hu_lv
    obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((linkEdges F v).filter (fun e => u ∈ e)).card)
    have he₁m := mem_filter.mp he₁
    have he₂m := mem_filter.mp he₂
    obtain ⟨he₁c, _, he₁sub⟩ := hle_props e₁ he₁m.1
    obtain ⟨he₂c, _, he₂sub⟩ := hle_props e₂ he₂m.1
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he₁m.2, he₁c]; decide : 0 < (e₁.erase u).card)
    obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he₂m.2, he₂c]; decide : 0 < (e₂.erase u).card)
    have hw₁_ne : w₁ ≠ u := (mem_erase.mp hw₁).1
    have hw₂_ne : w₂ ≠ u := (mem_erase.mp hw₂).1
    have he₁_eq : e₁ = {u, w₁} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact he₁m.2
        · exact (mem_erase.mp hw₁).2
      · rw [Finset.card_pair hw₁_ne.symm, he₁c]
    have he₂_eq : e₂ = {u, w₂} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact he₂m.2
        · exact (mem_erase.mp hw₂).2
      · rw [Finset.card_pair hw₂_ne.symm, he₂c]
    have hw12 : w₁ ≠ w₂ := fun h => he12 (by rw [he₁_eq, he₂_eq, h])
    have hsub3 : ({u, w₁, w₂} : Finset (Fin 11)) ⊆ linkVerts F v := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu_lv
      · exact he₁sub (mem_erase.mp hw₁).2
      · exact he₂sub (mem_erase.mp hw₂).2
    have hc3 : ({u, w₁, w₂} : Finset (Fin 11)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw12]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hw₁_ne.symm, hw₂_ne.symm⟩
    exact hc3 ▸ Finset.card_le_card hsub3
  -- Double counting `(linkEdges F v).card = (linkVerts F v).card`
  have hcard_eq : (linkEdges F v).card = (linkVerts F v).card := by
    let P := (linkVerts F v ×ˢ linkEdges F v).filter (fun pair => pair.1 ∈ pair.2)
    have hL : P.card = 2 * (linkVerts F v).card := by
      rw [Finset.card_filter, Finset.sum_product]
      have h1 : ∀ u ∈ linkVerts F v, (∑ e ∈ linkEdges F v, if u ∈ e then 1 else 0) = 2 := by
        intro u hu; rw [← Finset.card_filter]; exact hdeg2 u hu
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : P.card = 2 * (linkEdges F v).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have h1 : ∀ e ∈ linkEdges F v, (∑ u ∈ linkVerts F v, if u ∈ e then 1 else 0) = 2 := by
        intro e he
        rw [← Finset.card_filter]
        have hsub := (hle_props e he).2.2
        have hfeq : (linkVerts F v).filter (fun u => u ∈ e) = e := by
          ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfeq]
        exact (hle_props e he).1
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact ⟨hdeg2, hle_props, hcard3, hcard_eq⟩

/-! ### 2. 2D Vertex-Figure Projection and Unit Directions -/

/-- The 2D vertex-figure coordinates of `p j` (`j ≠ v`) in an orthonormal frame `(e₁, e₂, p v)`. -/
noncomputable def vfigCoord (p : Configuration 11) (v : Fin 11) (e₁ e₂ : Dir) (j : Fin 11) : ℝ × ℝ :=
  let d := 1 - dot (p v) (p j)
  (dot e₁ (p j) / d, dot e₂ (p j) / d)

/-- Any supporting plane through `p v` (`dot n (p v) = h > 0`, `dot n (p j) ≤ h`) translates
to the 2D linear inequality `dot e₁ n * q.1 + dot e₂ n * q.2 ≤ h` on `q = vfigCoord p v e₁ e₂ j`,
with equality iff `dot n (p j) = h`. -/
lemma vfig_support_ineq {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {v : Fin 11} {e₁ e₂ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1)
    (h12 : dot e₁ e₂ = 0) (h1v : dot e₁ (p v) = 0) (h2v : dot e₂ (p v) = 0)
    {n : Dir} {h : ℝ} (hnv : dot n (p v) = h) (hle : ∀ j, dot n (p j) ≤ h)
    {j : Fin 11} (hjv : j ≠ v) :
    let q := vfigCoord p v e₁ e₂ j
    dot e₁ n * q.1 + dot e₂ n * q.2 ≤ h ∧
    (dot e₁ n * q.1 + dot e₂ n * q.2 = h ↔ dot n (p j) = h) := by
  have hd : 0 < 1 - dot (p v) (p j) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs j) (hnc v j hjv.symm))
  have hexp := onb_dot h11 h22 (dot_self_eq_one hs v) h12 h1v h2v n (p j)
  rw [dot_comm (p v) n, hnv] at hexp
  have hid : (dot e₁ n * (vfigCoord p v e₁ e₂ j).1 + dot e₂ n * (vfigCoord p v e₁ e₂ j).2 - h) *
      (1 - dot (p v) (p j)) = dot n (p j) - h := by
    simp only [vfigCoord]
    field_simp [hd.ne']
    linarith
  constructor
  · nlinarith [hle j]
  · constructor
    · intro heq; rw [heq, sub_self, zero_mul] at hid; linarith
    · intro heq; rw [heq, sub_self] at hid
      rcases mul_eq_zero.mp hid with h0 | h0
      · linarith
      · linarith

/-- Every `u ∈ linkVerts F v` has `vfigCoord p v e₁ e₂ u ≠ (0, 0)`. -/
lemma vfigCoord_ne_zero {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {v : Fin 11} {e₁ e₂ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1)
    (h12 : dot e₁ e₂ = 0) (h1v : dot e₁ (p v) = 0) (h2v : dot e₂ (p v) = 0)
    {u : Fin 11} (hu : u ∈ linkVerts (listToTriangulation (hullFaces p)) v) :
    vfigCoord p v e₁ e₂ u ≠ (0, 0) := by
  simp only [linkVerts, mem_biUnion, mem_filter, listToTriangulation, List.mem_toFinset,
    List.mem_map] at hu
  obtain ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, hue⟩ := hu
  have huv : u ≠ v := (mem_erase.mp hue).1
  have huf : u ∈ faceToFinset f := (mem_erase.mp hue).2
  obtain ⟨S, hFS, hfS⟩ := (mem_hullFaces_iff p f).mp hf
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hFS
  have hh_pos : 0 < facetHeight p S hFS :=
    hc.trans_le (facet_height_bounds hs hnc hc hball hFS.1 hn_u hle hS).1
  have hsub := (facetFan_face_card_three hFS hfS).2
  have hnv : dot (facetNormal p S hFS) (p v) = facetHeight p S hFS := (hS v).mp (hsub hvf)
  have hnu : dot (facetNormal p S hFS) (p u) = facetHeight p S hFS := (hS u).mp (hsub huf)
  intro hzero
  have hsup := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle huv).2.mpr hnu
  rw [hzero] at hsup
  simp at hsup
  linarith

/-- Normalized unit direction `d_v(u) = q_v(u) / ‖q_v(u)‖` on `S¹ ⊂ ℝ²`. -/
noncomputable def vfigDir (p : Configuration 11) (v : Fin 11) (e₁ e₂ : Dir) (u : Fin 11) : ℝ × ℝ :=
  let q := vfigCoord p v e₁ e₂ u
  let r := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  (q.1 / r, q.2 / r)

lemma vfigDir_norm {p : Configuration 11} {v : Fin 11} {e₁ e₂ : Dir} {u : Fin 11}
    (hne : vfigCoord p v e₁ e₂ u ≠ (0, 0)) :
    let d := vfigDir p v e₁ e₂ u
    d.1 ^ 2 + d.2 ^ 2 = 1 ∧ 0 < Real.sqrt ((vfigCoord p v e₁ e₂ u).1 ^ 2 + (vfigCoord p v e₁ e₂ u).2 ^ 2) := by
  set q := vfigCoord p v e₁ e₂ u
  have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    have hne' : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
      by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
    rcases hne' with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg q.2]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg q.1]
  have hr : 0 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨?_, hr⟩
  simp only [vfigDir]
  change (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.2 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, hsq, div_self hpos.ne']

/-- `vfigDir` is injective on `linkVerts F v`! -/
lemma vfigDir_inj {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {v : Fin 11} {e₁ e₂ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1)
    (h12 : dot e₁ e₂ = 0) (h1v : dot e₁ (p v) = 0) (h2v : dot e₂ (p v) = 0)
    {u₁ u₂ : Fin 11}
    (hu₁ : u₁ ∈ linkVerts (listToTriangulation (hullFaces p)) v)
    (hu₂ : u₂ ∈ linkVerts (listToTriangulation (hullFaces p)) v)
    (heq : vfigDir p v e₁ e₂ u₁ = vfigDir p v e₁ e₂ u₂) :
    u₁ = u₂ := by
  have hne₁ := vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hu₁
  have hne₂ := vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hu₂
  have hr₁ := (vfigDir_norm hne₁).2
  have hr₂ := (vfigDir_norm hne₂).2
  let r₁ := Real.sqrt ((vfigCoord p v e₁ e₂ u₁).1 ^ 2 + (vfigCoord p v e₁ e₂ u₁).2 ^ 2)
  let r₂ := Real.sqrt ((vfigCoord p v e₁ e₂ u₂).1 ^ 2 + (vfigCoord p v e₁ e₂ u₂).2 ^ 2)
  let lam := r₁ / r₂
  have hlam_pos : 0 < lam := div_pos hr₁ hr₂
  have hq1 : (vfigCoord p v e₁ e₂ u₁).1 = lam * (vfigCoord p v e₁ e₂ u₂).1 := by
    have h := congrArg Prod.fst heq
    simp only [vfigDir] at h
    dsimp [lam, r₁, r₂]
    field_simp [hr₁.ne', hr₂.ne'] at h ⊢
    linarith
  have hq2 : (vfigCoord p v e₁ e₂ u₁).2 = lam * (vfigCoord p v e₁ e₂ u₂).2 := by
    have h := congrArg Prod.snd heq
    simp only [vfigDir] at h
    dsimp [lam, r₁, r₂]
    field_simp [hr₁.ne', hr₂.ne'] at h ⊢
    linarith
  -- Extract a supporting plane for `{v, u₁}` and one for `{v, u₂}` to prove `lam = 1`!
  have hex_sup : ∀ u ∈ linkVerts (listToTriangulation (hullFaces p)) v,
      u ≠ v ∧ ∃ (n : Dir) (h : ℝ), 0 < h ∧ dot n (p v) = h ∧ dot n (p u) = h ∧ ∀ j, dot n (p j) ≤ h := by
    intro u hu
    simp only [linkVerts, mem_biUnion, mem_filter, listToTriangulation, List.mem_toFinset,
      List.mem_map] at hu
    obtain ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, hue⟩ := hu
    obtain ⟨S, hFS, hfS⟩ := (mem_hullFaces_iff p f).mp hf
    obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hFS
    have hh_pos := hc.trans_le (facet_height_bounds hs hnc hc hball hFS.1 hn_u hle hS).1
    have hsub := (facetFan_face_card_three hFS hfS).2
    exact ⟨(mem_erase.mp hue).1, facetNormal p S hFS, facetHeight p S hFS, hh_pos,
      (hS v).mp (hsub hvf), (hS u).mp (hsub (mem_erase.mp hue).2), hle⟩
  obtain ⟨hu₁v, n₁, h₁, hh₁, hn₁v, hn₁u, hle₁⟩ := hex_sup u₁ hu₁
  obtain ⟨hu₂v, n₂, h₂, hh₂, hn₂v, hn₂u, hle₂⟩ := hex_sup u₂ hu₂
  have hlam_ge : 1 ≤ lam := by
    have he1 := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hn₁v hle₁ hu₁v).2.mpr hn₁u
    have hl2 := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hn₁v hle₁ hu₂v).1
    rw [hq1, hq2] at he1
    nlinarith
  have hlam_le : lam ≤ 1 := by
    have he2 := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hn₂v hle₂ hu₂v).2.mpr hn₂u
    have hl1 := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hn₂v hle₂ hu₁v).1
    rw [hq1, hq2] at hl1
    nlinarith
  have hlam_eq : lam = 1 := le_antisymm hlam_le hlam_ge
  rw [hlam_eq, one_mul] at hq1 hq2
  -- Now `vfigCoord u₁ = vfigCoord u₂` forces `p u₁ - p v` and `p u₂ - p v` to be parallel!
  by_contra hne12
  have hd₁ : 0 < 1 - dot (p v) (p u₁) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs u₁) (hnc v u₁ hu₁v.symm))
  have hd₂ : 0 < 1 - dot (p v) (p u₂) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs u₂) (hnc v u₂ hu₂v.symm))
  let t := (1 - dot (p v) (p u₁)) / (1 - dot (p v) (p u₂))
  have hvec : ∀ k : Fin 3, (p u₁ k - p v k) = t * (p u₂ k - p v k) := by
    have h1 := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p u₁)
    have h2 := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p u₂)
    have h3 := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p v)
    have he1_eq : dot e₁ (p u₁) = t * dot e₁ (p u₂) := by
      simp only [vfigCoord] at hq1; dsimp [t]; field_simp [hd₁.ne', hd₂.ne'] at hq1 ⊢; linarith
    have he2_eq : dot e₂ (p u₁) = t * dot e₂ (p u₂) := by
      simp only [vfigCoord] at hq2; dsimp [t]; field_simp [hd₁.ne', hd₂.ne'] at hq2 ⊢; linarith
    have hv_eq : dot (p v) (p u₁) - 1 = t * (dot (p v) (p u₂) - 1) := by
      dsimp [t]; field_simp [hd₂.ne']; ring
    intro k
    have hk1 := congrFun h1 k
    have hk2 := congrFun h2 k
    have hk3 := congrFun h3 k
    simp only [add3, smul3, h1v, h2v, dot_self_eq_one hs v] at hk1 hk2 hk3
    rw [hk1, hk2, hk3, he1_eq, he2_eq]
    linear_combination p v k * hv_eq
  -- Contradicts `three_unit_affineIndependent` for `(p v, p u₁, p u₂)`!
  have hind := three_unit_affineIndependent
    (dot_self_eq_one hs v) (dot_self_eq_one hs u₁) (dot_self_eq_one hs u₂)
    (hnc v u₁ hu₁v.symm) (hnc v u₂ hu₂v.symm) (hnc u₁ u₂ hne12)
  rw [affineIndependent_iff] at hind
  let w : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => t - 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -t
  have hw_sum : ∑ k : Fin 3, w k = 0 := by simp only [Fin.sum_univ_three, w]; ring
  have hw_vec : ∑ k : Fin 3, w k • (![(toLp 2 (p v) : E3), toLp 2 (p u₁), toLp 2 (p u₂)] k) = 0 := by
    ext k
    have hvk := hvec k
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    linarith
  have h1 := hind Finset.univ w hw_sum hw_vec 1 (Finset.mem_univ 1)
  simp [w] at h1

/-! ### 3. Stereographic sector lemma on the unit circle `S¹` -/

/-- Pure algebraic identity for `det2 (0, 0)` of two stereographic points on `S¹`. -/
lemma det2_origin_stereo (t₁ t₂ : ℝ) :
    det2 (0, 0) ((t₁ ^ 2 - 1) / (t₁ ^ 2 + 1), 2 * t₁ / (t₁ ^ 2 + 1))
                ((t₂ ^ 2 - 1) / (t₂ ^ 2 + 1), 2 * t₂ / (t₂ ^ 2 + 1)) =
    2 * (t₁ - t₂) * (1 + t₁ * t₂) / ((t₁ ^ 2 + 1) * (t₂ ^ 2 + 1)) := by
  have d1 : t₁ ^ 2 + 1 ≠ 0 := by positivity
  have d2 : t₂ ^ 2 + 1 ≠ 0 := by positivity
  simp only [det2]
  field_simp [d1, d2]
  ring

/-- On `S¹` with `c 0 = (1, 0)` and `c 1, ..., c (d-1)` in strictly descending stereographic order
`t_1 > t_2 > ... > t_{d-1}`, if `i, j : Fin d` are NOT cyclically adjacent (`j ≠ (i+1)%d` and
`i ≠ (j+1)%d`) and `0 < det2 (0, 0) (c i) (c j)`, then there exists `k : Fin d` (`k ≠ i, k ≠ j`)
strictly inside the `< π` sector from `c i` to `c j`:
`0 < det2 (0, 0) (c i) (c k)` and `0 < det2 (0, 0) (c k) (c j)`. -/
lemma circle_sector_witness {d : ℕ} (hd : 3 ≤ d)
    (u : Fin d → ℝ × ℝ)
    (hu0 : u ⟨0, by omega⟩ = (1, 0))
    (hcirc : ∀ i : Fin d, (u i).1 ^ 2 + (u i).2 ^ 2 = 1)
    (hne0 : ∀ i : Fin d, i.val ≠ 0 → (u i).1 ≠ 1 ∨ (u i).2 ≠ 0)
    (hdec : ∀ i j : Fin d, 0 < i.val → i.val < j.val →
      (u j).2 / (1 - (u j).1) < (u i).2 / (1 - (u i).1))
    {i j : Fin d} (hij : i ≠ j)
    (hn1 : j.val ≠ (i.val + 1) % d) (hn2 : i.val ≠ (j.val + 1) % d)
    (hpos : 0 < det2 (0, 0) (u i) (u j)) :
    ∃ k : Fin d, k ≠ i ∧ k ≠ j ∧
      0 < det2 (0, 0) (u i) (u k) ∧ 0 < det2 (0, 0) (u k) (u j) := by
  let t : Fin d → ℝ := fun idx => (u idx).2 / (1 - (u idx).1)
  have hstereo : ∀ idx : Fin d, idx.val ≠ 0 →
      u idx = ((t idx ^ 2 - 1) / (t idx ^ 2 + 1), 2 * t idx / (t idx ^ 2 + 1)) := by
    intro idx hne
    have h := circle_stereo_coords (by norm_num : (0 : ℝ) < 1) (by simpa using hcirc idx) (hne0 idx hne)
    exact Prod.ext (by simpa [t] using h.2.1) (by simpa [t] using h.2.2)
  -- Helper: `det2 (0, 0) (u a) (u b)` in terms of `t a, t b` when `a, b ≠ 0`.
  have hdet_nz : ∀ a b : Fin d, a.val ≠ 0 → b.val ≠ 0 →
      det2 (0, 0) (u a) (u b) = 2 * (t a - t b) * (1 + t a * t b) / ((t a ^ 2 + 1) * (t b ^ 2 + 1)) := by
    intro a b ha hb
    rw [hstereo a ha, hstereo b hb, det2_origin_stereo]
  -- Case split on whether `i = 0`, `j = 0`, `0 < i < j`, or `0 < j < i`!
  by_cases hi0 : i.val = 0
  · -- `i = 0`, `j ≠ 0`, `j ≠ 1`, `j ≠ d - 1`. Pick `k = 1`!
    have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
    have hj1 : 1 < j.val := by
      have hmod : (i.val + 1) % d = 1 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
      omega
    have hk_ne_i : (⟨1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hk_ne_j : (⟨1, by omega⟩ : Fin d) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨⟨1, by omega⟩, hk_ne_i, hk_ne_j, ?_, ?_⟩
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hu0, hstereo j hj0] at hpos
      simp only [det2] at hpos
      have htj_pos : 0 < t j := by
        have hden : 0 < t j ^ 2 + 1 := by positivity
        have : 0 < 2 * t j / (t j ^ 2 + 1) := by linarith
        exact (div_pos_iff_of_pos_right hden).mp this |> fun h => by linarith
      have ht1_gt : t j < t ⟨1, by omega⟩ := hdec ⟨1, by omega⟩ j (by dsimp; omega) hj1
      rw [hi_eq, hu0, hstereo ⟨1, by omega⟩ (by dsimp; omega)]
      simp only [det2]
      have hden : 0 < t ⟨1, by omega⟩ ^ 2 + 1 := by positivity
      have : 0 < 2 * t ⟨1, by omega⟩ / (t ⟨1, by omega⟩ ^ 2 + 1) := div_pos (by linarith) hden
      linarith
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hu0, hstereo j hj0] at hpos
      simp only [det2] at hpos
      have htj_pos : 0 < t j := by
        have hden : 0 < t j ^ 2 + 1 := by positivity
        have : 0 < 2 * t j / (t j ^ 2 + 1) := by linarith
        exact (div_pos_iff_of_pos_right hden).mp this |> fun h => by linarith
      have ht1_gt : t j < t ⟨1, by omega⟩ := hdec ⟨1, by omega⟩ j (by dsimp; omega) hj1
      rw [hdet_nz ⟨1, by omega⟩ j (by dsimp; omega) hj0]
      apply div_pos _ (by positivity)
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht1_gt)) (by nlinarith)
  · by_cases hj0 : j.val = 0
    · -- `j = 0`, `i ≠ 0`, `i ≠ d - 1`, `i ≠ 1`. Pick `k = d - 1`!
      have hid : i.val < d - 1 := by
        have : i.val ≠ d - 1 := by
          intro h; apply hn1; rw [hj0, h]
          have hd1 : d - 1 + 1 = d := by omega
          rw [hd1, Nat.mod_self]
        omega
      have hk_ne_i : (⟨d - 1, by omega⟩ : Fin d) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hk_ne_j : (⟨d - 1, by omega⟩ : Fin d) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hu0, hstereo i hi0] at hpos
      simp only [det2] at hpos
      have hti_neg : t i < 0 := by
        have hden : 0 < t i ^ 2 + 1 := by positivity
        have hneg : 2 * t i / (t i ^ 2 + 1) < 0 := by linarith
        have h2t : 2 * t i < 0 := by
          rcases div_neg_iff.mp hneg with ⟨_, h2⟩ | ⟨h1, _⟩
          · linarith
          · exact h1
        linarith
      have htd_lt : t ⟨d - 1, by omega⟩ < t i := hdec i ⟨d - 1, by omega⟩ (by omega) hid
      refine ⟨⟨d - 1, by omega⟩, hk_ne_i, hk_ne_j, ?_, ?_⟩
      · rw [hdet_nz i ⟨d - 1, by omega⟩ hi0 (by dsimp; omega)]
        apply div_pos _ (by positivity)
        exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr htd_lt)) (by nlinarith)
      · have huj : u j = (1, 0) := by rw [hj_eq, hu0]
        rw [huj, hstereo ⟨d - 1, by omega⟩ (by dsimp; omega)]
        simp only [det2]
        have hden : 0 < t ⟨d - 1, by omega⟩ ^ 2 + 1 := by positivity
        have : 2 * t ⟨d - 1, by omega⟩ / (t ⟨d - 1, by omega⟩ ^ 2 + 1) < 0 :=
          div_neg_of_neg_of_pos (by linarith) hden
        linarith
    · -- Both `i ≠ 0` and `j ≠ 0`!
      rw [hdet_nz i j hi0 hj0] at hpos
      have hprod : 0 < (t i - t j) * (1 + t i * t j) := by
        have hden : 0 < (t i ^ 2 + 1) * (t j ^ 2 + 1) := by positivity
        have := (div_pos_iff_of_pos_right hden).mp hpos
        linarith
      have hij_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · -- `0 < i < j`: since `j ≠ i + 1`, we have `i + 1 < j`. Pick `k = i + 1`!
        have hgap : i.val + 1 < j.val := by
          have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        let k : Fin d := ⟨i.val + 1, by omega⟩
        have hki : k ≠ i := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
        have hkj : k ≠ j := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
        have hti_gt_tj : t j < t i := hdec i j (by omega) hlt
        have h1_pos : 0 < 1 + t i * t j := by nlinarith
        have hti_gt_tk : t k < t i := hdec i k (by omega) (by dsimp [k]; omega)
        have htk_gt_tj : t j < t k := hdec k j (by dsimp [k]; omega) hgap
        refine ⟨k, hki, hkj, ?_, ?_⟩
        · rw [hdet_nz i k hi0 (by dsimp [k]; omega)]
          apply div_pos _ (by positivity)
          have : 0 < 1 + t i * t k := by
            by_cases hti0 : 0 ≤ t i
            · nlinarith
            · nlinarith
          nlinarith
        · rw [hdet_nz k j (by dsimp [k]; omega) hj0]
          apply div_pos _ (by positivity)
          have : 0 < 1 + t k * t j := by
            by_cases htj0 : t j ≤ 0
            · nlinarith
            · nlinarith
          nlinarith
      · -- `0 < j < i`: wraps around `0`, so `t i < t j`, hence `1 + t i * t j < 0`, so `t i < 0 < t j`!
        -- Pick `k = 0`!
        have hti_lt_tj : t i < t j := hdec j i (by omega) hgt
        have h1_neg : 1 + t i * t j < 0 := by nlinarith
        have hti_neg : t i < 0 := by nlinarith
        have htj_pos : 0 < t j := by nlinarith
        let k : Fin d := ⟨0, by omega⟩
        have hki : k ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        have hkj : k ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        refine ⟨k, hki, hkj, ?_, ?_⟩
        · rw [hu0, hstereo i hi0]
          simp only [det2]
          have hden : 0 < t i ^ 2 + 1 := by positivity
          have : 2 * t i / (t i ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hden
          linarith
        · rw [hu0, hstereo j hj0]
          simp only [det2]
          have hden : 0 < t j ^ 2 + 1 := by positivity
          have : 0 < 2 * t j / (t j ^ 2 + 1) := div_pos (by linarith) hden
          linarith

/-! ### 4. Main Theorem: Condition 3 (`IsSingleCycle`) -/

set_option maxHeartbeats 600000 in
/-- No link vertex `w ∈ linkVerts F v \ {a, b}` can lie in the strict `< π` vertex-figure sector
between the two other corners `a, b` of a face `{v, a, b} ∈ F`. -/
lemma no_link_vertex_in_face_sector {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {v : Fin 11} {e₁ e₂ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1)
    (h12 : dot e₁ e₂ = 0) (h1v : dot e₁ (p v) = 0) (h2v : dot e₂ (p v) = 0)
    {a b w : Fin 11}
    (hab_link : ({a, b} : Finset (Fin 11)) ∈ linkEdges (listToTriangulation (hullFaces p)) v)
    (hw_lv : w ∈ linkVerts (listToTriangulation (hullFaces p)) v)
    (hwa : w ≠ a) (hwb : w ≠ b)
    (hD : 0 < det2 (0, 0) (vfigCoord p v e₁ e₂ a) (vfigCoord p v e₁ e₂ b))
    (h1 : 0 < det2 (0, 0) (vfigCoord p v e₁ e₂ a) (vfigCoord p v e₁ e₂ w))
    (h2 : 0 < det2 (0, 0) (vfigCoord p v e₁ e₂ w) (vfigCoord p v e₁ e₂ b)) :
    False := by
  -- Recover the face `f ∈ facetFan p S hF` with `faceToFinset f = {v, a, b}`.
  simp only [linkEdges, mem_image, mem_filter, listToTriangulation, List.mem_toFinset,
    List.mem_map] at hab_link
  obtain ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, her⟩ := hab_link
  obtain ⟨S, hF, hfS⟩ := (mem_hullFaces_iff p f).mp hf
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < facetHeight p S hF := hc.trans_le hge
  have hsubS := (facetFan_face_card_three hF hfS).2
  have hcard3 := (facetFan_face_card_three hF hfS).1
  have haf : a ∈ faceToFinset f := by
    have : a ∈ (faceToFinset f).erase v := by rw [her]; simp
    exact (mem_erase.mp this).2
  have hbf : b ∈ faceToFinset f := by
    have : b ∈ (faceToFinset f).erase v := by rw [her]; simp
    exact (mem_erase.mp this).2
  have hav : a ≠ v := by
    have : a ∈ (faceToFinset f).erase v := by rw [her]; simp
    exact (mem_erase.mp this).1
  have hbv : b ≠ v := by
    have : b ∈ (faceToFinset f).erase v := by rw [her]; simp
    exact (mem_erase.mp this).1
  have hab : a ≠ b := by
    intro h; subst h
    have hce : ((faceToFinset f).erase v).card = 2 := by rw [Finset.card_erase_of_mem hvf, hcard3]
    rw [her] at hce; simp at hce
  -- Also recover a supporting plane for `{v, w}` from `hw_lv`.
  have hw_sup : w ≠ v ∧ ∃ (nw : Dir) (hw : ℝ), 0 < hw ∧ dot nw (p v) = hw ∧ dot nw (p w) = hw ∧ ∀ j, dot nw (p j) ≤ hw := by
    have hw_lv' := hw_lv
    simp only [linkVerts, mem_biUnion, mem_filter, listToTriangulation, List.mem_toFinset,
      List.mem_map] at hw_lv'
    obtain ⟨_, ⟨⟨fw, hfw, rfl⟩, hvfw⟩, hwe⟩ := hw_lv'
    obtain ⟨Sw, hFw, hfwS⟩ := (mem_hullFaces_iff p fw).mp hfw
    obtain ⟨hnw_u, hlew, hSw⟩ := facetNormal_spec hFw
    have hhw_pos := hc.trans_le (facet_height_bounds hs hnc hc hball hFw.1 hnw_u hlew hSw).1
    have hsubSw := (facetFan_face_card_three hFw hfwS).2
    exact ⟨(mem_erase.mp hwe).1, facetNormal p Sw hFw, facetHeight p Sw hFw, hhw_pos,
      (hSw v).mp (hsubSw hvfw), (hSw w).mp (hsubSw (mem_erase.mp hwe).2), hlew⟩
  obtain ⟨hwv, nw, hw_h, hhw_pos, hnwv, hnww, hlew⟩ := hw_sup
  -- Express `q_w = s • q_a + t • q_b` with `s > 0, t > 0` via 2D Cramer's rule!
  set qa := vfigCoord p v e₁ e₂ a
  set qb := vfigCoord p v e₁ e₂ b
  set qw := vfigCoord p v e₁ e₂ w
  set D := det2 (0, 0) qa qb
  let s := det2 (0, 0) qw qb / D
  let t := det2 (0, 0) qa qw / D
  have hs_pos : 0 < s := div_pos h2 hD
  have ht_pos : 0 < t := div_pos h1 hD
  have hD_ne : D ≠ 0 := hD.ne'
  have hqw1 : qw.1 = s * qa.1 + t * qb.1 := by
    dsimp [s, t]; field_simp [hD_ne]; simp only [D, det2]; ring
  have hqw2 : qw.2 = s * qa.2 + t * qb.2 := by
    dsimp [s, t]; field_simp [hD_ne]; simp only [D, det2]; ring
  -- Apply `vfig_support_ineq` for `(n, h)` and `(nw, hw_h)` to get `s + t = 1` and `w ∈ S`!
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  have hnv : dot n (p v) = h := (hS v).mp (hsubS hvf)
  have hna : dot n (p a) = h := (hS a).mp (hsubS haf)
  have hnb : dot n (p b) = h := (hS b).mp (hsubS hbf)
  have hLa := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle hav).2.mpr hna
  have hLb := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle hbv).2.mpr hnb
  have hLw := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle hwv).1
  have hLwa := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnwv hlew hav).1
  have hLwb := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnwv hlew hbv).1
  have hLww := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnwv hlew hwv).2.mpr hnww
  have hst_le : s + t ≤ 1 := by
    have hval : dot e₁ n * qw.1 + dot e₂ n * qw.2 = (s + t) * h := by
      rw [hqw1, hqw2]; linear_combination s * hLa + t * hLb
    nlinarith
  have hst_ge : 1 ≤ s + t := by
    have hval : dot e₁ nw * qw.1 + dot e₂ nw * qw.2 =
        s * (dot e₁ nw * qa.1 + dot e₂ nw * qa.2) + t * (dot e₁ nw * qb.1 + dot e₂ nw * qb.2) := by
      rw [hqw1, hqw2]; ring
    nlinarith
  have hst_eq : s + t = 1 := le_antisymm hst_le hst_ge
  have hnw_eq : dot n (p w) = h := by
    apply (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle hwv).2.mp
    rw [hqw1, hqw2]
    linear_combination s * hLa + t * hLb + h * hst_eq
  have hwS : w ∈ S := (hS w).mpr hnw_eq
  -- Lift `qw = s • qa + t • qb` to 3D: `p w - p v = α (p a - p v) + β (p b - p v)` with `α > 0, β > 0`!
  have hda : 0 < 1 - dot (p v) (p a) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs a) (hnc v a hav.symm))
  have hdb : 0 < 1 - dot (p v) (p b) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs b) (hnc v b hbv.symm))
  have hdw : 0 < 1 - dot (p v) (p w) :=
    sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs w) (hnc v w hwv.symm))
  let α := s * (1 - dot (p v) (p w)) / (1 - dot (p v) (p a))
  let β := t * (1 - dot (p v) (p w)) / (1 - dot (p v) (p b))
  have hα_pos : 0 < α := div_pos (mul_pos hs_pos hdw) hda
  have hβ_pos : 0 < β := div_pos (mul_pos ht_pos hdw) hdb
  have h3d : ∀ k : Fin 3, p w k - p v k = α * (p a k - p v k) + β * (p b k - p v k) := by
    have hw_exp := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p w)
    have ha_exp := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p a)
    have hb_exp := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p b)
    have hv_exp := onb_expand h11 h22 (dot_self_eq_one hs v) h12 h1v h2v (p v)
    have he1 : dot e₁ (p w) = α * dot e₁ (p a) + β * dot e₁ (p b) := by
      simp only [qa, qb, qw, vfigCoord] at hqw1
      dsimp [α, β]; field_simp [hda.ne', hdb.ne', hdw.ne'] at hqw1 ⊢; linarith
    have he2 : dot e₂ (p w) = α * dot e₂ (p a) + β * dot e₂ (p b) := by
      simp only [qa, qb, qw, vfigCoord] at hqw2
      dsimp [α, β]; field_simp [hda.ne', hdb.ne', hdw.ne'] at hqw2 ⊢; linarith
    have hvv : dot (p v) (p w) - 1 = α * (dot (p v) (p a) - 1) + β * (dot (p v) (p b) - 1) := by
      have hαa : α * (dot (p v) (p a) - 1) = -s * (1 - dot (p v) (p w)) := by
        dsimp [α]; field_simp [hda.ne']; ring
      have hβb : β * (dot (p v) (p b) - 1) = -t * (1 - dot (p v) (p w)) := by
        dsimp [β]; field_simp [hdb.ne']; ring
      rw [hαa, hβb]
      linear_combination (1 - dot (p v) (p w)) * hst_eq
    intro k
    have hkw := congrFun hw_exp k
    have hka := congrFun ha_exp k
    have hkb := congrFun hb_exp k
    have hkv := congrFun hv_exp k
    simp only [add3, smul3, h1v, h2v, dot_self_eq_one hs v] at hkw hka hkb hkv
    rw [hkw, hka, hkb, hkv, he1, he2]
    linear_combination p v k * hvv
  -- Project `h3d` onto the 2D frame `(e1S, e2S)` of facet `S`!
  set v₀ := facetBase S hF
  set L := facetRest p S hF
  set e1S := facetE1 p n h v₀
  set e2S := facetE2 p n h v₀
  let x : Fin 11 → ℝ × ℝ := fun j => facetCoord2 e1S e2S (p j)
  have hx1 : (x w).1 - (x v).1 = α * ((x a).1 - (x v).1) + β * ((x b).1 - (x v).1) := by
    have hdot : ∀ d : Dir, dot d (p w) - dot d (p v) =
        α * (dot d (p a) - dot d (p v)) + β * (dot d (p b) - dot d (p v)) := by
      intro d
      have h0 := h3d 0; have h1' := h3d 1; have h2' := h3d 2
      simp only [dot, Fin.sum_univ_three]
      linear_combination d 0 * h0 + d 1 * h1' + d 2 * h2'
    exact hdot e1S
  have hx2 : (x w).2 - (x v).2 = α * ((x a).2 - (x v).2) + β * ((x b).2 - (x v).2) := by
    have hdot : ∀ d : Dir, dot d (p w) - dot d (p v) =
        α * (dot d (p a) - dot d (p v)) + β * (dot d (p b) - dot d (p v)) := by
      intro d
      have h0 := h3d 0; have h1' := h3d 1; have h2' := h3d 2
      simp only [dot, Fin.sum_univ_three]
      linear_combination d 0 * h0 + d 1 * h1' + d 2 * h2'
    exact hdot e2S
  -- Therefore `det2 (x v) (x a) (x w) = β * det2 (x v) (x a) (x b)` and
  -- `det2 (x v) (x w) (x b) = α * det2 (x v) (x a) (x b)`!
  -- Thus `det2 (x v) (x a) (x w) * det2 (x v) (x w) (x b) = α * β * (det2 (x v) (x a) (x b)) ^ 2 > 0`!
  have hdet_aw : det2 (x v) (x a) (x w) = β * det2 (x v) (x a) (x b) := by
    simp only [det2, hx1, hx2]; ring
  have hdet_wb : det2 (x v) (x w) (x b) = α * det2 (x v) (x a) (x b) := by
    simp only [det2, hx1, hx2]; ring
  -- Now unpack `f = (v₀, L[i], L[i+1])` and check the 3 possible positions of `v`!
  have hfan_mem : f ∈ facetFan p S hF ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), f = (v₀, L[i], L[i + 1]) :=
    mem_fanFromBase_iff
  obtain ⟨i, hi, hf_eq⟩ := hfan_mem.mp hfS
  rw [hf_eq] at hvf her
  have hi' : i < L.length := by omega
  have hnd : L.Nodup := facetRest_nodup hF
  have hpos_base : ∀ {r s : ℕ} (hr : r < L.length) (hs' : s < L.length), r < s →
      0 < det2 (x v₀) (x L[r]) (x L[s]) :=
    fun hr hs' hrs => facet_det2_pos_base hs hnc hc hball hF hr hs' hrs
  have hpos_three : ∀ {r s u : ℕ} (hr : r < L.length) (hs' : s < L.length) (hu : u < L.length),
      r < s → s < u → 0 < det2 (x L[r]) (x L[s]) (x L[u]) :=
    fun hr hs' hu hrs hsu => facet_det2_pos_three hs hnc hc hball hF hr hs' hu hrs hsu
  -- Helper: `{v, a, b} = {v₀, L[i], L[i+1]}`
  have hface_eq : faceToFinset (v₀, L[i], L[i + 1]) = {v, a, b} := by
    rw [← Finset.insert_erase hvf, her]
  -- Helper: if `{v, w} ⊆ S` is a non-adjacent chord of `S` not containing `v₀`, impossible because
  -- `w ∈ linkVerts F v` implies `{v, w} ∈ edges F`, hence in `facetFan p S hF`!
  have hno_nonadj_chord : ∀ (r m : ℕ) (hr : r < L.length) (hm : m < L.length),
      v = L[r] → w = L[m] → (r + 1 < m ∨ m + 1 < r) → False := by
    intro r m hr hm hvr hwm hgap
    have hvw_edge : ({v, w} : Finset (Fin 11)) ∈ edges (listToTriangulation (hullFaces p)) := by
      simp only [linkVerts, mem_biUnion, mem_filter] at hw_lv
      obtain ⟨t, ⟨htF, hvt⟩, hwt⟩ := hw_lv
      rw [mem_edges_iff]
      refine ⟨t, htF, ?_, Finset.card_pair hwv.symm⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvt
      · exact (mem_erase.mp hwt).2
    obtain ⟨t, htF, hsub, _⟩ := mem_edges_iff.mp hvw_edge
    simp only [listToTriangulation, List.mem_toFinset, List.mem_map] at htF
    obtain ⟨g, hg, rfl⟩ := htF
    obtain ⟨S', hF', hgS'⟩ := (mem_hullFaces_iff p g).mp hg
    have hnotbd : ¬ IsFacetBoundaryEdge S hF {v, w} := by
      dsimp only [IsFacetBoundaryEdge]
      have hL_def : (facetRest p S hF).length = L.length := rfl
      have hmem_L : ∀ z ∈ facetRest p S hF, z ≠ facetBase S hF := fun z hz => ((mem_facetRest hF).mp hz).2
      have hvr' : v = (facetRest p S hF)[r] := hvr
      have hwm' : w = (facetRest p S hF)[m] := hwm
      rintro (⟨h0, heq⟩ | ⟨k, hk, heq⟩ | ⟨hm0, heq⟩)
      · have : facetBase S hF ∈ ({v, w} : Finset (Fin 11)) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h'
        · exact hmem_L _ (List.getElem_mem hr) (hvr'.symm.trans h'.symm)
        · exact hmem_L _ (List.getElem_mem hm) (hwm'.symm.trans h'.symm)
      · have hv_in : (facetRest p S hF)[r] ∈ ({(facetRest p S hF)[k], (facetRest p S hF)[k + 1]} : Finset (Fin 11)) := by
          rw [← heq, ← hvr']; simp
        have hw_in : (facetRest p S hF)[m] ∈ ({(facetRest p S hF)[k], (facetRest p S hF)[k + 1]} : Finset (Fin 11)) := by
          rw [← heq, ← hwm']; simp
        simp only [mem_insert, mem_singleton] at hv_in hw_in
        have hrk : r = k ∨ r = k + 1 := by
          rcases hv_in with h' | h'
          · left; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨r, hr⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨r, hr⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
        have hmk : m = k ∨ m = k + 1 := by
          rcases hw_in with h' | h'
          · left; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨m, hm⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨m, hm⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
        have hcontra : ∀ a b k : ℕ, (a = k ∨ a = k + 1) → (b = k ∨ b = k + 1) →
            (a + 1 < b ∨ b + 1 < a) → False := by intro a b k ha hb h; omega
        exact hcontra r m k hrk hmk hgap
      · have : facetBase S hF ∈ ({v, w} : Finset (Fin 11)) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h'
        · exact hmem_L _ (List.getElem_mem hr) (hvr'.symm.trans h'.symm)
        · exact hmem_L _ (List.getElem_mem hm) (hwm'.symm.trans h'.symm)
    have hSeq : S' = S := nonadjacent_chord_unique_facet hs hnc hc hball hF hF' hwv.symm
      (hsubS (hf_eq ▸ hvf)) hwS ((facetFan_face_card_three hF' hgS').2 (hsub (by simp)))
      ((facetFan_face_card_three hF' hgS').2 (hsub (by simp))) hnotbd
    subst hSeq
    rcases fan_edge_cases hF hgS' hsub (Finset.card_pair hwv.symm) with hbd | ⟨k, _, hk2, hpeq⟩
    · exact hnotbd hbd
    · have : facetBase S' hF ∈ ({v, w} : Finset (Fin 11)) := by rw [hpeq]; simp
      simp only [mem_insert, mem_singleton] at this
      have hmem_L : ∀ z ∈ L, z ≠ v₀ := fun z hz => ((mem_facetRest hF).mp hz).2
      rcases this with h' | h'
      · exact hmem_L _ (List.getElem_mem hr) (hvr.symm.trans h'.symm)
      · exact hmem_L _ (List.getElem_mem hm) (hwm.symm.trans h'.symm)
  -- Helper: `det2 (x v) (x a) (x w)` and `det2 (x v) (x w) (x b)` have the SAME nonzero sign!
  -- Specifically, `0 < det2 (x v) (x a) (x w) * det2 (x v) (x w) (x b)` if `det2 (x v) (x a) (x b) ≠ 0`.
  have hsame_sign : ∀ (d₁ d₂ : ℝ), d₁ = det2 (x v) (x a) (x w) → d₂ = det2 (x v) (x w) (x b) →
      (d₁ < 0 ∧ 0 < d₂) ∨ (0 < d₁ ∧ d₂ < 0) → False := by
    intro d₁ d₂ hd₁ hd₂ hcase
    rw [hdet_aw] at hd₁; rw [hdet_wb] at hd₂
    have hprod : d₁ * d₂ = α * β * (det2 (x v) (x a) (x b)) ^ 2 := by rw [hd₁, hd₂]; ring
    have hnn : 0 ≤ d₁ * d₂ := by rw [hprod]; positivity
    rcases hcase with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> nlinarith only [hnn, h1', h2']
  -- Now split on `v ∈ {v₀, L[i], L[i+1]}`!
  have hv_cases : v = v₀ ∨ v = L[i] ∨ v = L[i + 1] := by
    simpa [faceToFinset] using hvf
  rcases hv_cases with hv_eq | hv_eq | hv_eq
  · -- Case 1: `v = v₀`, so `{a, b} = {L[i], L[i+1]}`, `w = L[m]` with `m < i` or `i + 1 < m`.
    have hw_ne_v0 : w ≠ v₀ := fun h' => hwv (h'.trans hv_eq.symm)
    have hwL : w ∈ L := (mem_facetRest hF).mpr ⟨hwS, hw_ne_v0⟩
    obtain ⟨m, hm, hwm⟩ := List.mem_iff_getElem.mp hwL
    have hab_eq : ({a, b} : Finset (Fin 11)) = {L[i], L[i + 1]} := by
      have h1 : (faceToFinset (v₀, L[i], L[i + 1])).erase v₀ = {L[i], L[i + 1]} := by
        ext z; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
        have hmi := ((mem_facetRest hF).mp (List.getElem_mem hi')).2
        have hmi1 := ((mem_facetRest hF).mp (List.getElem_mem hi)).2
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact (hne rfl).elim
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨hmi, Or.inr (Or.inl rfl)⟩
          · exact ⟨hmi1, Or.inr (Or.inr rfl)⟩
      rw [← her, hv_eq, h1]
    have hm_ne_i : m ≠ i := by
      intro h'; subst h'
      have : w ∈ ({a, b} : Finset (Fin 11)) := by rw [hab_eq, hwm]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    have hm_ne_i1 : m ≠ i + 1 := by
      intro h'; subst h'
      have : w ∈ ({a, b} : Finset (Fin 11)) := by rw [hab_eq, hwm]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    have hab_cases : (a = L[i] ∧ b = L[i + 1]) ∨ (a = L[i + 1] ∧ b = L[i]) := by
      have ha' : a ∈ ({L[i], L[i + 1]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
      have hb' : b ∈ ({L[i], L[i + 1]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
      simp only [mem_insert, mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (hab rfl).elim
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact (hab rfl).elim
    rcases lt_or_gt_of_ne hm_ne_i with hmi | hgt
    · -- `m < i < i + 1`
      have h1' := hpos_base hm hi' hmi
      have h2' := hpos_base hm hi (by omega)
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hsame_sign (det2 (x v) (x L[i]) (x w)) (det2 (x v) (x w) (x L[i + 1])) rfl rfl (Or.inl ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_swap]; linarith
        · rw [hv_eq, ← hwm]; exact h2'
      · refine hsame_sign (det2 (x v) (x L[i + 1]) (x w)) (det2 (x v) (x w) (x L[i])) rfl rfl (Or.inl ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_swap]; linarith
        · rw [hv_eq, ← hwm]; exact h1'
    · -- `i < i + 1 < m`
      have hmi1 : i + 1 < m := by omega
      have h1' := hpos_base hi' hm hgt
      have h2' := hpos_base hi hm hmi1
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hsame_sign (det2 (x v) (x L[i]) (x w)) (det2 (x v) (x w) (x L[i + 1])) rfl rfl (Or.inr ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm]; exact h1'
        · rw [hv_eq, ← hwm, det2_swap]; linarith
      · refine hsame_sign (det2 (x v) (x L[i + 1]) (x w)) (det2 (x v) (x w) (x L[i])) rfl rfl (Or.inr ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm]; exact h2'
        · rw [hv_eq, ← hwm, det2_swap]; linarith
  · -- Case 2: `v = L[i]`, so `{a, b} = {v₀, L[i+1]}`.
    have hab_eq : ({a, b} : Finset (Fin 11)) = {v₀, L[i + 1]} := by
      have h1 : (faceToFinset (v₀, L[i], L[i + 1])).erase L[i] = {v₀, L[i + 1]} := by
        ext z; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
        have hmi := ((mem_facetRest hF).mp (List.getElem_mem hi')).2
        have hne12 : L[i] ≠ L[i + 1] := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨i + 1, hi⟩) h'; simp at this
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · left; rfl
          · exact (hne rfl).elim
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨hmi.symm, Or.inl rfl⟩
          · exact ⟨hne12.symm, Or.inr (Or.inr rfl)⟩
      rw [← her, hv_eq, h1]
    have hw_ne_v0 : w ≠ v₀ := fun h' => by
      have : w ∈ ({a, b} : Finset (Fin 11)) := by rw [hab_eq, h']; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    have hwL : w ∈ L := (mem_facetRest hF).mpr ⟨hwS, hw_ne_v0⟩
    obtain ⟨m, hm, hwm⟩ := List.mem_iff_getElem.mp hwL
    have hm_ne_i : m ≠ i := fun h' => hwv (by subst h'; exact hwm.symm.trans hv_eq.symm)
    have hm_ne_i1 : m ≠ i + 1 := fun h' => by
      have : w ∈ ({a, b} : Finset (Fin 11)) := by subst h'; rw [hab_eq, ← hwm]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    rcases lt_or_gt_of_ne hm_ne_i with hmi | hgt
    · -- `m < i < i + 1`: opposite `det2` signs!
      have h1' := hpos_base hm hi' hmi
      have h2' := hpos_three hm hi' hi hmi (by omega)
      have hab_cases : (a = v₀ ∧ b = L[i + 1]) ∨ (a = L[i + 1] ∧ b = v₀) := by
        have ha' : a ∈ ({v₀, L[i + 1]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
        have hb' : b ∈ ({v₀, L[i + 1]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
        simp only [mem_insert, mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (hab rfl).elim
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact (hab rfl).elim
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hsame_sign (det2 (x v) (x v₀) (x w)) (det2 (x v) (x w) (x L[i + 1])) rfl rfl (Or.inr ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_rot2]; exact h1'
        · rw [hv_eq, ← hwm, det2_swap, det2_cycle]; linarith
      · refine hsame_sign (det2 (x v) (x L[i + 1]) (x w)) (det2 (x v) (x w) (x v₀)) rfl rfl (Or.inr ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_cycle]; exact h2'
        · rw [hv_eq, ← hwm, det2_swap, det2_rot2]; linarith
    · -- `i + 1 < m`: `{v, w} = {L[i], L[m]}` is a non-adjacent chord of `S`!
      exact hno_nonadj_chord i m hi' hm hv_eq hwm.symm (Or.inl (by omega))
  · -- Case 3: `v = L[i+1]`, so `{a, b} = {v₀, L[i]}`.
    have hab_eq : ({a, b} : Finset (Fin 11)) = {v₀, L[i]} := by
      have h1 : (faceToFinset (v₀, L[i], L[i + 1])).erase L[i + 1] = {v₀, L[i]} := by
        ext z; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
        have hmi1 := ((mem_facetRest hF).mp (List.getElem_mem hi)).2
        have hne12 : L[i] ≠ L[i + 1] := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨i + 1, hi⟩) h'; simp at this
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · left; rfl
          · right; rfl
          · exact (hne rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨hmi1.symm, Or.inl rfl⟩
          · exact ⟨hne12, Or.inr (Or.inl rfl)⟩
      rw [← her, hv_eq, h1]
    have hw_ne_v0 : w ≠ v₀ := fun h' => by
      have : w ∈ ({a, b} : Finset (Fin 11)) := by rw [hab_eq, h']; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    have hwL : w ∈ L := (mem_facetRest hF).mpr ⟨hwS, hw_ne_v0⟩
    obtain ⟨m, hm, hwm⟩ := List.mem_iff_getElem.mp hwL
    have hm_ne_i1 : m ≠ i + 1 := fun h' => hwv (by subst h'; exact hwm.symm.trans hv_eq.symm)
    have hm_ne_i : m ≠ i := fun h' => by
      have : w ∈ ({a, b} : Finset (Fin 11)) := by subst h'; rw [hab_eq, ← hwm]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> contradiction
    rcases lt_or_gt_of_ne hm_ne_i1 with hmi | hgt
    · -- `m < i`: `{v, w} = {L[i+1], L[m]}` is a non-adjacent chord of `S`!
      exact hno_nonadj_chord (i + 1) m hi hm hv_eq hwm.symm (Or.inr (by omega))
    · -- `i < i + 1 < m`: opposite `det2` signs!
      have h1' := hpos_base hi hm hgt
      have h2' := hpos_three hi' hi hm (by omega) hgt
      have hab_cases : (a = v₀ ∧ b = L[i]) ∨ (a = L[i] ∧ b = v₀) := by
        have ha' : a ∈ ({v₀, L[i]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
        have hb' : b ∈ ({v₀, L[i]} : Finset (Fin 11)) := by rw [← hab_eq]; simp
        simp only [mem_insert, mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (hab rfl).elim
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact (hab rfl).elim
      rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hsame_sign (det2 (x v) (x v₀) (x w)) (det2 (x v) (x w) (x L[i])) rfl rfl (Or.inl ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_swap, det2_cycle]; linarith
        · rw [hv_eq, ← hwm, det2_cycle]; exact h2'
      · refine hsame_sign (det2 (x v) (x L[i]) (x w)) (det2 (x v) (x w) (x v₀)) rfl rfl (Or.inl ⟨?_, ?_⟩)
        · rw [hv_eq, ← hwm, det2_swap, det2_cycle]; linarith
        · rw [hv_eq, ← hwm, det2_cycle]; exact h1'

/-- Condition 3 of `SimplicialSphere`: for every vertex `v : Fin 11`, the link of `v` in
`listToTriangulation (hullFaces p)` is a single simple cycle of length `d ≥ 3`. -/
theorem hullFaces_link_single_cycle {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (v : Fin 11) :
    IsSingleCycle (listToTriangulation (hullFaces p)) v := by
  classical
  set F := listToTriangulation (hullFaces p)
  obtain ⟨_, hle_props, hcard3, hcard_eq⟩ := link_two_regular hs hnc hc hball v
  change 3 ≤ (linkVerts F v).card at hcard3
  change (linkEdges F v).card = (linkVerts F v).card at hcard_eq
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (linkVerts F v).card)
  -- Construct orthonormal basis `(e₁, e₂, p v)` with `e₁` pointing in the direction of `p u₀ ⊥ p v`!
  have hu₀v : u₀ ≠ v := by
    simp only [linkVerts, mem_biUnion, mem_filter] at hu₀
    obtain ⟨_, _, hue⟩ := hu₀
    exact (mem_erase.mp hue).1
  have hpu₀_ne : sub3 (p u₀) (smul3 (dot (p v) (p u₀)) (p v)) ≠ 0 := by
    intro hz
    obtain ⟨e1_tmp, he1_tmp, he1v⟩ := exists_unit_orth (p v) (dot_self_eq_one hs v)
    let e2_tmp := cross3 (p v) e1_tmp
    have he2_tmp : dot e2_tmp e2_tmp = 1 := by
      simp only [e2_tmp, dot_cross_self, dot_self_eq_one hs v, he1_tmp, he1v]; ring
    have he12 : dot e1_tmp e2_tmp = 0 := dot_cross_right (p v) e1_tmp
    have he2v : dot e2_tmp (p v) = 0 := by dsimp only [e2_tmp]; rw [dot_comm, dot_cross_left]
    have hne0 := vfigCoord_ne_zero hs hnc hc hball he1_tmp he2_tmp he12 (dot_comm (p v) e1_tmp ▸ he1v) he2v hu₀
    have hpu_eq : p u₀ = smul3 (dot (p v) (p u₀)) (p v) := by
      funext k; have hk := congrFun hz k; simp only [sub3, smul3, Pi.zero_apply] at hk ⊢; linarith
    apply hne0
    ext
    · change dot e1_tmp (p u₀) / (1 - dot (p v) (p u₀)) = 0
      rw [hpu_eq, dot_smul_right, dot_comm e1_tmp (p v), he1v, mul_zero, zero_div]
    · change dot e2_tmp (p u₀) / (1 - dot (p v) (p u₀)) = 0
      rw [hpu_eq, dot_smul_right, he2v, mul_zero, zero_div]
  let w₀ := sub3 (p u₀) (smul3 (dot (p v) (p u₀)) (p v))
  have hww₀ : 0 < dot w₀ w₀ := (dot_self_pos_iff w₀).mpr hpu₀_ne
  let r₀ := Real.sqrt (dot w₀ w₀)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr hww₀
  let e₁ := smul3 r₀⁻¹ w₀
  let e₂ := cross3 (p v) e₁
  have h1v : dot e₁ (p v) = 0 := by
    simp only [e₁, w₀, dot_smul_left, dot_sub_left, dot_comm (p u₀) (p v), dot_self_eq_one hs v]; ring
  have h11 : dot e₁ e₁ = 1 := by
    simp only [e₁, dot_smul_left, dot_smul_right]
    have hsq : r₀ ^ 2 = dot w₀ w₀ := Real.sq_sqrt hww₀.le
    field_simp [hr₀.ne']; linarith
  have h22 : dot e₂ e₂ = 1 := by
    simp only [e₂, dot_cross_self, dot_self_eq_one hs v, h11, dot_comm (p v) e₁, h1v]; ring
  have h12 : dot e₁ e₂ = 0 := dot_cross_right (p v) e₁
  have h2v : dot e₂ (p v) = 0 := by dsimp only [e₂]; rw [dot_comm, dot_cross_left]
  -- Check `vfigDir p v e₁ e₂ u₀ = (1, 0)`!
  have hd_u₀ : vfigDir p v e₁ e₂ u₀ = (1, 0) := by
    have hdu₀ : 0 < 1 - dot (p v) (p u₀) :=
      sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs u₀) (hnc v u₀ hu₀v.symm))
    have he1u₀ : dot e₁ (p u₀) = r₀ := by
      have h1 : dot w₀ (p u₀) = dot w₀ w₀ := by
        simp only [w₀, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
          dot_self_eq_one hs v, dot_comm (p u₀) (p v)]; ring
      simp only [e₁, dot_smul_left, h1]
      have hsq : r₀ ^ 2 = dot w₀ w₀ := Real.sq_sqrt hww₀.le
      field_simp [hr₀.ne']; linarith
    have he2u₀ : dot e₂ (p u₀) = 0 := by
      have hpu₀ : p u₀ = add3 (smul3 r₀ e₁) (smul3 (dot (p v) (p u₀)) (p v)) := by
        funext k; simp only [add3, smul3, e₁, w₀, sub3]; field_simp [hr₀.ne']; ring
      have h21 : dot e₂ e₁ = 0 := (dot_comm e₂ e₁).trans h12
      rw [hpu₀]; change dot e₂ (add3 (smul3 r₀ e₁) (smul3 (dot (p v) (p u₀)) (p v))) = 0
      rw [dot_add_right, dot_smul_right, h21, dot_smul_right, h2v]; ring
    have hq_pos : 0 < r₀ / (1 - dot (p v) (p u₀)) := div_pos hr₀ hdu₀
    ext
    · simp only [vfigDir, vfigCoord, he1u₀, he2u₀, zero_div, sq, zero_mul, add_zero,
        Real.sqrt_mul_self hq_pos.le, div_self hq_pos.ne']
    · simp only [vfigDir, vfigCoord, he2u₀, zero_div]
  -- Sort `(linkVerts F v).erase u₀` by descending `d.2 / (1 - d.1)`!
  let key : Fin 11 → ℝ := fun u =>
    let d := vfigDir p v e₁ e₂ u
    d.2 / (1 - d.1)
  let rest : List (Fin 11) :=
    ((linkVerts F v).erase u₀).toList.mergeSort (fun a b => decide (key b ≤ key a))
  let C : List (Fin 11) := u₀ :: rest
  have hrest_perm : rest.Perm ((linkVerts F v).erase u₀).toList := List.mergeSort_perm _ _
  have hrest_nodup : rest.Nodup := hrest_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hrest_mem : ∀ x, x ∈ rest ↔ x ∈ linkVerts F v ∧ x ≠ u₀ := by
    intro x; rw [hrest_perm.mem_iff, Finset.mem_toList, Finset.mem_erase, and_comm]
  have hrest_len : rest.length = (linkVerts F v).card - 1 := by
    rw [hrest_perm.length_eq, Finset.length_toList, Finset.card_erase_of_mem hu₀]
  have hC_nodup : C.Nodup := List.nodup_cons.mpr ⟨fun h => ((hrest_mem u₀).mp h).2 rfl, hrest_nodup⟩
  have hC_len : C.length = (linkVerts F v).card := by
    simp only [C, List.length_cons, hrest_len]; omega
  have hC_mem : ∀ x, x ∈ C ↔ x ∈ linkVerts F v := by
    intro x; simp only [C, List.mem_cons, hrest_mem]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact hu₀
      · exact hx
    · intro hx; by_cases h : x = u₀
      · left; exact h
      · right; exact ⟨hx, h⟩
  let d := (linkVerts F v).card
  let cEmb : Fin d ↪ Fin 11 :=
    ⟨fun i => C[i.val]'(by omega), fun i j hij => by
      have hinj := List.nodup_iff_injective_getElem.mp hC_nodup
      have := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.ext (by simpa using this)⟩
  have hcEmb_lv : ∀ i : Fin d, cEmb i ∈ linkVerts F v := fun i =>
    (hC_mem _).mp (List.getElem_mem (by omega))
  have hcEmb_ne_v : ∀ i : Fin d, cEmb i ≠ v := fun i => by
    have hi := hcEmb_lv i
    simp only [linkVerts, mem_biUnion, mem_filter] at hi
    obtain ⟨_, _, hue⟩ := hi
    exact (mem_erase.mp hue).1
  -- Verify `key` is strictly decreasing on `rest`!
  have hrest_pw : rest.Pairwise (fun a b => key b < key a) := by
    have hms := List.pairwise_mergeSort
      (le := fun a b : Fin 11 => decide (key b ≤ key a))
      (l := ((linkVerts F v).erase u₀).toList)
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (key b) (key a))
    have hle_pw : rest.Pairwise (fun a b => key b ≤ key a) :=
      hms.imp (fun {a b} hab => by simpa [decide_eq_true_eq] using hab)
    have hmem_pw : rest.Pairwise (fun a b => (a ∈ linkVerts F v ∧ a ≠ u₀) ∧ (b ∈ linkVerts F v ∧ b ≠ u₀)) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj _ =>
        ⟨(hrest_mem _).mp (List.getElem_mem hi), (hrest_mem _).mp (List.getElem_mem hj)⟩
    refine ((hle_pw.and hrest_nodup).and hmem_pw).imp ?_
    rintro a b ⟨⟨hba, hne⟩, ⟨ha_lv, ha0⟩, ⟨hb_lv, hb0⟩⟩
    refine lt_of_le_of_ne hba fun heq => hne ?_
    have hda := (vfigDir_norm (vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v ha_lv)).1
    have hdb := (vfigDir_norm (vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hb_lv)).1
    have hnea : (vfigDir p v e₁ e₂ a).1 ≠ 1 ∨ (vfigDir p v e₁ e₂ a).2 ≠ 0 := by
      by_contra h'; push Not at h'
      exact ha0 (vfigDir_inj hs hnc hc hball h11 h22 h12 h1v h2v ha_lv hu₀ (by rw [hd_u₀]; exact Prod.ext h'.1 h'.2))
    have hneb : (vfigDir p v e₁ e₂ b).1 ≠ 1 ∨ (vfigDir p v e₁ e₂ b).2 ≠ 0 := by
      by_contra h'; push Not at h'
      exact hb0 (vfigDir_inj hs hnc hc hball h11 h22 h12 h1v h2v hb_lv hu₀ (by rw [hd_u₀]; exact Prod.ext h'.1 h'.2))
    obtain ⟨_, hxa, hya⟩ := circle_stereo_coords (by norm_num : (0 : ℝ) < 1) (by simpa using hda) hnea
    obtain ⟨_, hxb, hyb⟩ := circle_stereo_coords (by norm_num : (0 : ℝ) < 1) (by simpa using hdb) hneb
    apply vfigDir_inj hs hnc hc hball h11 h22 h12 h1v h2v ha_lv hb_lv
    exact Prod.ext
      (by rw [hxa, hxb]; exact congrArg (fun t => 1 * (t ^ 2 - 1) / (t ^ 2 + 1)) heq.symm)
      (by rw [hya, hyb]; exact congrArg (fun t => 2 * 1 * t / (t ^ 2 + 1)) heq.symm)
  -- Show `linkEdges F v ⊆ cycleEdges cEmb`!
  let cycleEdges : Finset (Finset (Fin 11)) :=
    Finset.univ.image (fun i : Fin d => ({cEmb i, cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)))
  have hsub : linkEdges F v ⊆ cycleEdges := by
    intro e he
    obtain ⟨hecard, _, hesub⟩ := hle_props e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
    have ha_lv : a ∈ linkVerts F v := hesub (by simp)
    have hb_lv : b ∈ linkVerts F v := hesub (by simp)
    obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ((hC_mem a).mpr ha_lv)
    obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp ((hC_mem b).mpr hb_lv)
    let i : Fin d := ⟨ia, by omega⟩
    let j : Fin d := ⟨ib, by omega⟩
    have hci : cEmb i = a := ha_eq
    have hcj : cEmb j = b := hb_eq
    have hij : i ≠ j := fun h => hab (by rw [← hci, ← hcj, h])
    -- Check `det2 (0, 0) (vfigDir a) (vfigDir b) ≠ 0`!
    have hdet_ne : det2 (0, 0) (vfigDir p v e₁ e₂ a) (vfigDir p v e₁ e₂ b) ≠ 0 := by
      intro hz
      have hna := vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v ha_lv
      have hnb := vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hb_lv
      have hda := (vfigDir_norm hna).1
      have hdb := (vfigDir_norm hnb).1
      -- Two unit vectors with `det2 (0, 0) da db = 0` satisfy `db = da` or `db = -da`.
      set da := vfigDir p v e₁ e₂ a
      set db := vfigDir p v e₁ e₂ b
      have hcross : da.1 * db.2 = da.2 * db.1 := by simp only [det2] at hz; linarith
      have hdot_sq : (da.1 * db.1 + da.2 * db.2) ^ 2 = 1 := by
        have hid : (da.1 * db.1 + da.2 * db.2) ^ 2 + (da.1 * db.2 - da.2 * db.1) ^ 2 =
            (da.1 ^ 2 + da.2 ^ 2) * (db.1 ^ 2 + db.2 ^ 2) := by ring
        rw [hda, hdb] at hid
        nlinarith only [hid, hcross]
      have hdot_pm : da.1 * db.1 + da.2 * db.2 = 1 ∨ da.1 * db.1 + da.2 * db.2 = -1 := by
        have : (da.1 * db.1 + da.2 * db.2 - 1) * (da.1 * db.1 + da.2 * db.2 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
      rcases hdot_pm with hp1 | hm1
      · have heq_d : da = db := by
          have hsum0 : (da.1 - db.1) ^ 2 + (da.2 - db.2) ^ 2 = 0 := by
            linear_combination hda + hdb - 2 * hp1
          exact Prod.ext (by nlinarith only [hsum0, sq_nonneg (da.1 - db.1), sq_nonneg (da.2 - db.2)])
                         (by nlinarith only [hsum0, sq_nonneg (da.1 - db.1), sq_nonneg (da.2 - db.2)])
        exact hab (vfigDir_inj hs hnc hc hball h11 h22 h12 h1v h2v ha_lv hb_lv heq_d)
      · have hneg_d : db.1 = -da.1 ∧ db.2 = -da.2 := by
          have hsum0 : (da.1 + db.1) ^ 2 + (da.2 + db.2) ^ 2 = 0 := by
            linear_combination hda + hdb + 2 * hm1
          exact ⟨by nlinarith only [hsum0, sq_nonneg (da.1 + db.1), sq_nonneg (da.2 + db.2)],
                 by nlinarith only [hsum0, sq_nonneg (da.1 + db.1), sq_nonneg (da.2 + db.2)]⟩
        have he' := he
        simp only [F, linkEdges, mem_image, mem_filter, listToTriangulation, List.mem_toFinset,
          List.mem_map] at he'
        obtain ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, her⟩ := he'
        obtain ⟨S, hFS, hfS⟩ := (mem_hullFaces_iff p f).mp hf
        obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hFS
        have hh_pos := hc.trans_le (facet_height_bounds hs hnc hc hball hFS.1 hn_u hle hS).1
        have hsubS := (facetFan_face_card_three hFS hfS).2
        have hnv : dot (facetNormal p S hFS) (p v) = facetHeight p S hFS := (hS v).mp (hsubS hvf)
        have ha_er : a ∈ (faceToFinset f).erase v := by rw [her]; simp
        have hb_er : b ∈ (faceToFinset f).erase v := by rw [her]; simp
        have hLa := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle (mem_erase.mp ha_er).1).2.mpr
          ((hS a).mp (hsubS (mem_erase.mp ha_er).2))
        have hLb := (vfig_support_ineq hs hnc h11 h22 h12 h1v h2v hnv hle (mem_erase.mp hb_er).1).2.mpr
          ((hS b).mp (hsubS (mem_erase.mp hb_er).2))
        have hra := (vfigDir_norm hna).2
        have hrb := (vfigDir_norm hnb).2
        have h1 : (vfigCoord p v e₁ e₂ b).1 / Real.sqrt ((vfigCoord p v e₁ e₂ b).1 ^ 2 + (vfigCoord p v e₁ e₂ b).2 ^ 2) =
            -((vfigCoord p v e₁ e₂ a).1 / Real.sqrt ((vfigCoord p v e₁ e₂ a).1 ^ 2 + (vfigCoord p v e₁ e₂ a).2 ^ 2)) := hneg_d.1
        have h2 : (vfigCoord p v e₁ e₂ b).2 / Real.sqrt ((vfigCoord p v e₁ e₂ b).1 ^ 2 + (vfigCoord p v e₁ e₂ b).2 ^ 2) =
            -((vfigCoord p v e₁ e₂ a).2 / Real.sqrt ((vfigCoord p v e₁ e₂ a).1 ^ 2 + (vfigCoord p v e₁ e₂ a).2 ^ 2)) := hneg_d.2
        have hL_dir_a : dot e₁ (facetNormal p S hFS) * da.1 + dot e₂ (facetNormal p S hFS) * da.2 > 0 := by
          have : dot e₁ (facetNormal p S hFS) * da.1 + dot e₂ (facetNormal p S hFS) * da.2 =
              facetHeight p S hFS / Real.sqrt ((vfigCoord p v e₁ e₂ a).1 ^ 2 + (vfigCoord p v e₁ e₂ a).2 ^ 2) := by
            simp only [da, vfigDir]; field_simp [hra.ne']; linarith
          rw [this]; exact div_pos hh_pos hra
        have hL_dir_b : dot e₁ (facetNormal p S hFS) * db.1 + dot e₂ (facetNormal p S hFS) * db.2 > 0 := by
          have : dot e₁ (facetNormal p S hFS) * db.1 + dot e₂ (facetNormal p S hFS) * db.2 =
              facetHeight p S hFS / Real.sqrt ((vfigCoord p v e₁ e₂ b).1 ^ 2 + (vfigCoord p v e₁ e₂ b).2 ^ 2) := by
            simp only [db, vfigDir]; field_simp [hrb.ne']; linarith
          rw [this]; exact div_pos hh_pos hrb
        rw [hneg_d.1, hneg_d.2] at hL_dir_b
        linarith
    -- Now prove `j.val = (i.val + 1) % d ∨ i.val = (j.val + 1) % d`!
    have hadj : j.val = (i.val + 1) % d ∨ i.val = (j.val + 1) % d := by
      by_contra hnot
      push Not at hnot
      have hu_circ : ∀ k : Fin d, (vfigDir p v e₁ e₂ (cEmb k)).1 ^ 2 + (vfigDir p v e₁ e₂ (cEmb k)).2 ^ 2 = 1 :=
        fun k => (vfigDir_norm (vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v (hcEmb_lv k))).1
      have hu_ne0 : ∀ k : Fin d, k.val ≠ 0 →
          (vfigDir p v e₁ e₂ (cEmb k)).1 ≠ 1 ∨ (vfigDir p v e₁ e₂ (cEmb k)).2 ≠ 0 := by
        intro k hk0; by_contra h'; push Not at h'
        have hck_eq : cEmb k = u₀ :=
          vfigDir_inj hs hnc hc hball h11 h22 h12 h1v h2v (hcEmb_lv k) hu₀ (by rw [hd_u₀]; exact Prod.ext h'.1 h'.2)
        have h0 : cEmb ⟨0, by omega⟩ = u₀ := rfl
        have := cEmb.injective (hck_eq.trans h0.symm)
        exact hk0 (congrArg Fin.val this)
      have hu_dec : ∀ k₁ k₂ : Fin d, 0 < k₁.val → k₁.val < k₂.val →
          (vfigDir p v e₁ e₂ (cEmb k₂)).2 / (1 - (vfigDir p v e₁ e₂ (cEmb k₂)).1) <
          (vfigDir p v e₁ e₂ (cEmb k₁)).2 / (1 - (vfigDir p v e₁ e₂ (cEmb k₁)).1) := by
        intro k₁ k₂ hk1 hk12
        have h1 : cEmb k₁ = rest[k₁.val - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁.val ≠ 0)
          simp only [cEmb, Function.Embedding.coeFn_mk, C, hm]; rfl
        have h2 : cEmb k₂ = rest[k₂.val - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂.val ≠ 0)
          simp only [cEmb, Function.Embedding.coeFn_mk, C, hm]; rfl
        rw [h1, h2]
        exact List.pairwise_iff_getElem.mp hrest_pw (k₁.val - 1) (k₂.val - 1) (by omega) (by omega) (by omega)
      -- Helper to lift `det2 (0, 0) (vfigDir x) (vfigDir y) > 0` to `det2 (0, 0) (vfigCoord x) (vfigCoord y) > 0`
      have hlift : ∀ x y : Fin 11, x ∈ linkVerts F v → y ∈ linkVerts F v →
          0 < det2 (0, 0) (vfigDir p v e₁ e₂ x) (vfigDir p v e₁ e₂ y) →
          0 < det2 (0, 0) (vfigCoord p v e₁ e₂ x) (vfigCoord p v e₁ e₂ y) := by
        intro x y hx hy hpos
        have hrx := (vfigDir_norm (vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hx)).2
        have hry := (vfigDir_norm (vfigCoord_ne_zero hs hnc hc hball h11 h22 h12 h1v h2v hy)).2
        have hrel : det2 (0, 0) (vfigDir p v e₁ e₂ x) (vfigDir p v e₁ e₂ y) =
            det2 (0, 0) (vfigCoord p v e₁ e₂ x) (vfigCoord p v e₁ e₂ y) /
            (Real.sqrt ((vfigCoord p v e₁ e₂ x).1 ^ 2 + (vfigCoord p v e₁ e₂ x).2 ^ 2) *
             Real.sqrt ((vfigCoord p v e₁ e₂ y).1 ^ 2 + (vfigCoord p v e₁ e₂ y).2 ^ 2)) := by
          simp only [det2, vfigDir]; ring
        rw [hrel] at hpos
        exact (div_pos_iff_of_pos_right (mul_pos hrx hry)).mp hpos
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · -- `det2 (0, 0) (d b) (d a) > 0`
        have hpos_ba : 0 < det2 (0, 0) (vfigDir p v e₁ e₂ (cEmb j)) (vfigDir p v e₁ e₂ (cEmb i)) := by
          rw [hcj, hci, det2_swap]; linarith
        obtain ⟨k, hkj, hki, hk1, hk2⟩ :=
          circle_sector_witness hcard3 (fun idx => vfigDir p v e₁ e₂ (cEmb idx)) hd_u₀ hu_circ hu_ne0 hu_dec
            hij.symm hnot.2 hnot.1 hpos_ba
        exact no_link_vertex_in_face_sector hs hnc hc hball h11 h22 h12 h1v h2v
          (Finset.pair_comm a b ▸ he) (hcEmb_lv k) (fun h => hkj (cEmb.injective (h.trans hcj.symm)))
          (fun h => hki (cEmb.injective (h.trans hci.symm)))
          (hlift b a hb_lv ha_lv (hcj ▸ hci ▸ hpos_ba))
          (hlift b (cEmb k) hb_lv (hcEmb_lv k) (hcj ▸ hk1))
          (hlift (cEmb k) a (hcEmb_lv k) ha_lv (hci ▸ hk2))
      · -- `det2 (0, 0) (d a) (d b) > 0`
        have hpos_ab : 0 < det2 (0, 0) (vfigDir p v e₁ e₂ (cEmb i)) (vfigDir p v e₁ e₂ (cEmb j)) := by
          rw [hci, hcj]; exact hpos
        obtain ⟨k, hki, hkj, hk1, hk2⟩ :=
          circle_sector_witness hcard3 (fun idx => vfigDir p v e₁ e₂ (cEmb idx)) hd_u₀ hu_circ hu_ne0 hu_dec
            hij hnot.1 hnot.2 hpos_ab
        exact no_link_vertex_in_face_sector hs hnc hc hball h11 h22 h12 h1v h2v
          he (hcEmb_lv k) (fun h => hki (cEmb.injective (h.trans hci.symm)))
          (fun h => hkj (cEmb.injective (h.trans hcj.symm)))
          (hlift a b ha_lv hb_lv hpos)
          (hlift a (cEmb k) ha_lv (hcEmb_lv k) (hci ▸ hk1))
          (hlift (cEmb k) b (hcEmb_lv k) hb_lv (hcj ▸ hk2))
    simp only [cycleEdges, mem_image, mem_univ, true_and]
    rcases hadj with hj_eq | hi_eq
    · refine ⟨i, ?_⟩
      have hj' : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = j := Fin.ext hj_eq.symm
      rw [hj', hci, hcj]
    · refine ⟨j, ?_⟩
      have hi' : (⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := Fin.ext hi_eq.symm
      rw [hi', hci, hcj, Finset.pair_comm]
  -- Equal cardinality forces `linkEdges F v = cycleEdges`!
  have hcyc_le : cycleEdges.card ≤ (linkEdges F v).card := by
    calc cycleEdges.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Finset.card_fin d
      _ = (linkEdges F v).card := hcard_eq.symm
  exact ⟨d, hcard3, cEmb, hcEmb_ne_v, Finset.eq_of_subset_of_card_le hsub hcyc_le⟩

/-! ### 5. 1-Skeleton Connectivity (`connected`) -/

set_option maxHeartbeats 600000 in
/-- For any `u ≠ target`, there exists an adjacent vertex `w` (`adj F u w`) with
`dot (p target) (p w) > dot (p target) (p u)`. -/
lemma exists_ascent_neighbor {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {u target : Fin 11} (hne : u ≠ target) :
    ∃ w : Fin 11, adj (listToTriangulation (hullFaces p)) u w ∧
      dot (p target) (p u) < dot (p target) (p w) := by
  set F := listToTriangulation (hullFaces p)
  obtain ⟨_, hle_props, hcard3, _⟩ := link_two_regular hs hnc hc hball u
  change 3 ≤ (linkVerts F u).card at hcard3
  -- Helper: every `w ∈ linkVerts F u` satisfies `adj F u w`.
  have hadj_of_lv : ∀ w ∈ linkVerts F u, adj F u w := by
    intro w hw
    simp only [linkVerts, mem_biUnion, mem_filter] at hw
    obtain ⟨t, ⟨htF, hut⟩, hwe⟩ := hw
    rw [adj, mem_edges_iff]
    refine ⟨t, htF, ?_, Finset.card_pair (mem_erase.mp hwe).1.symm⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hut
    · exact (mem_erase.mp hwe).2
  -- Easy case: if `dot (p target) (p u) = -1` (antipodal!), ANY `w ∈ linkVerts F u` works!
  by_cases hant : dot (p target) (p u) = -1
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (linkVerts F u).card)
    have hwu : w ≠ u := by
      simp only [linkVerts, mem_biUnion, mem_filter] at hw
      obtain ⟨_, _, hwe⟩ := hw; exact (mem_erase.mp hwe).1
    -- `p u = -p target`, so `p w ≠ -p target` (since `p w ≠ p u`), hence `dot (p target) (p w) > -1`!
    have hpu_neg : p u = smul3 (-1) (p target) := by
      have h0 : dot (add3 (p target) (p u)) (add3 (p target) (p u)) = 0 := by
        simp only [dot_add_left, dot_add_right, dot_self_eq_one hs target, dot_self_eq_one hs u,
          dot_comm (p u) (p target), hant]; ring
      have heq := (dot_self_eq_zero_iff _).mp h0
      funext k; have hk := congrFun heq k; simp only [add3, smul3, Pi.zero_apply] at hk ⊢; linarith
    have hgt : -1 < dot (p target) (p w) := by
      have hsum_ne : add3 (p target) (p w) ≠ 0 := by
        intro hz; apply hnc w u hwu; funext k
        have hk := congrFun hz k; have hpk := congrFun hpu_neg k
        simp only [add3, smul3, Pi.zero_apply] at hk hpk; linarith
      have hpos := (dot_self_pos_iff _).mpr hsum_ne
      simp only [dot_add_left, dot_add_right, dot_self_eq_one hs target, dot_self_eq_one hs w,
        dot_comm (p w) (p target)] at hpos
      linarith
    exact ⟨w, hadj_of_lv w hw, by linarith⟩
  · -- General case: `dot (p target) (p u) > -1`.
    have hdot_gt : -1 < dot (p target) (p u) := by
      have hnn : 0 ≤ dot (add3 (p target) (p u)) (add3 (p target) (p u)) := dot_self_nonneg _
      simp only [dot_add_left, dot_add_right, dot_self_eq_one hs target, dot_self_eq_one hs u,
        dot_comm (p u) (p target)] at hnn
      exact lt_of_le_of_ne (by linarith) (Ne.symm hant)
    -- Build orthonormal basis `(e₁, e₂, p u)` with `e₁` pointing in the direction of `p target ⊥ p u`!
    let wt := sub3 (p target) (smul3 (dot (p u) (p target)) (p u))
    have hwt_pos : 0 < dot wt wt := by
      have heq : dot wt wt = 1 - (dot (p u) (p target)) ^ 2 := by
        simp only [wt, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
          dot_self_eq_one hs target, dot_self_eq_one hs u, dot_comm (p target) (p u)]; ring
      have hlt1 : dot (p u) (p target) < 1 :=
        unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs target) (hnc u target hne)
      rw [heq, dot_comm (p u) (p target)] at *
      nlinarith
    let rt := Real.sqrt (dot wt wt)
    have hrt : 0 < rt := Real.sqrt_pos.mpr hwt_pos
    let e₁ := smul3 rt⁻¹ wt
    let e₂ := cross3 (p u) e₁
    have h1u : dot e₁ (p u) = 0 := by
      simp only [e₁, wt, dot_smul_left, dot_sub_left, dot_comm (p target) (p u), dot_self_eq_one hs u]; ring
    have h11 : dot e₁ e₁ = 1 := by
      simp only [e₁, dot_smul_left, dot_smul_right]
      have hsq : rt ^ 2 = dot wt wt := Real.sq_sqrt hwt_pos.le
      field_simp [hrt.ne']; linarith
    have h22 : dot e₂ e₂ = 1 := by
      simp only [e₂, dot_cross_self, dot_self_eq_one hs u, h11, dot_comm (p u) e₁, h1u]; ring
    have h12 : dot e₁ e₂ = 0 := dot_cross_right (p u) e₁
    have h2u : dot e₂ (p u) = 0 := by dsimp only [e₂]; rw [dot_comm, dot_cross_left]
    -- Use `BoundaryMesh.covers` on the ray `p u + ε (p target - p u)` — OR even simpler,
    -- take a face `{u, a, b}` whose vertex-figure segment `[q_u(a), q_u(b)]` crosses the positive `e₁`-ray!
    -- Wait: by `hullFaces_link_single_cycle u`, we ALREADY have the cycle `cEmb` around `0`!
    -- Even better: for the ray `y_t = (1 - t) p u + t p target`? No, just use `BoundaryMesh.covers`
    -- on `x = (1 - ε) p u + ε • e₁`? No, the positive `e₁`-ray in `vfigCoord` MUST hit some link edge!
    -- Let's check: the link cycle `cEmb : Fin d ↪ Fin 11` has vertices `u_i = vfigCoord u (cEmb i)`.
    -- Wait: we can prove directly that there exists `{a, b} ∈ linkEdges F u` such that `q_u(target)`
    -- is a nonnegative linear combination `s • q_u(a) + t • q_u(b)` (`s ≥ 0, t ≥ 0, s + t > 0`)!
    -- How? By `BoundaryMesh.covers`!
    -- Pick a tiny `ε > 0` such that `x_ε = (1 - ε) p u + ε p target`... wait: `x_ε` is in `hull p`!
    -- Actually, look at the ray from `0 ∈ interior(hull p)` through `p u + δ • e₁`? No, even simpler:
    -- Suppose for contradiction that `∀ w ∈ linkVerts F u, dot (p target) (p w) ≤ dot (p target) (p u)`!
    -- Wait: what if `q_u(target)` has `q_u(target).1 > 0, q_u(target).2 = 0`!
    -- Since `(0, 0)` is strictly inside the closed polygon formed by the link cycle, SOME link edge
    -- `{a, b}` crosses the positive x-axis `{ (x, 0) | x > 0 }`!
    -- Let's check that in 10 lines!
    -- Look at `y_i = (q_u(cEmb i)).2` along the cycle `cEmb` (`i = 0, ..., d-1`)!
    -- Since `0 ∈ interior(hull p)`, can ALL `q_u(w)` (`w ∈ linkVerts F u`) lie in `{q | q.1 ≤ 0}`?
    -- NO! Because if `∀ w ∈ linkVerts F u, dot e₁ (p w) ≤ 0`:
    -- wait: we want `{a, b} ∈ linkEdges F u` with `q_u(a).2 ≤ 0 ≤ q_u(b).2` (or vice versa) and `det2 (0,0) qa qb > 0`!
    -- EVEN SIMPLER: by `BoundaryMesh.covers`, take ANY `s > 0` and shoot the ray from `0` in direction `p u + s • e₁`!
    -- Let `y_s := normalize(p u + s • e₁)` for small `s > 0`!
    -- Wait: for `s` small enough, the ray `ℝ_{>0} y_s` hits a face `f` containing `u`!!
    -- YES!! Because `hullFaces p` is a FINITE list!
    -- For every face `f ∈ hullFaces p` NOT containing `u`, its supporting plane `(n_f, h_f)` satisfies
    -- `dot n_f (p u) < h_f` (wait: unless `u` is in the SAME facet `S` as `f`!
    -- Wait: if `u ∈ S`, then `dot n_f (p u) = h_f`, and if `f` doesn't contain `u`, `p u ∉ conv(f)`!).
    -- Even better: `hullFaces_link_single_cycle` ALREADY tells us `linkEdges F u` is a cycle!
    -- Even simpler: pick `s` = `1 / (k + 1)` for `k : ℕ`, let `y_k = normalize(p u + (1/(k+1)) • e₁)`.
    -- By `BoundaryMesh.covers`, each ray `y_k` hits some face `f_k ∈ hullFaces p`!
    -- Since `hullFaces p` is FINITE, by pigeonhole some face `f ∈ hullFaces p` is hit for infinitely many `k`!
    -- Since `f` is closed and `y_k → p u`, `p u ∈ flat p f _ false`!
    -- Since `p u` is an extreme point of `hull p` (unique maximizer of `dot (p u)`), `u` MUST be a vertex of `f`!!
    -- AND for ANY `k` where `y_k` hits `f` (with `t_k • y_k = a • p u + b • p v₁ + c • p v₂`, `a,b,c ≥ 0`, `a+b+c = 1`, `t_k > 0`):
    -- Take `dot (p target)` of both sides!!
    -- Wait: `t_k * dot (p target) y_k = a * dot (p target) (p u) + b * dot (p target) (p v₁) + c * dot (p target) (p v₂)`!
    -- Wait: `t_k ≤ 1` (since `t_k • y_k ∈ hull p ⊆ closedBall 0 1`), so we need `t_k`!
    -- No, take `dot (p target) (t_k • y_k - p u)`?
    -- CHECK `t_k • y_k = (t_k / √(1 + s²)) (p u + s • e₁)`!
    -- Compare `dot (p u)` of both sides:
    -- `t_k / √(1 + s²) = a + b * dot (p u) (p v₁) + c * dot (p u) (p v₂)`!
    -- So `t_k / √(1 + s²) * s • e₁ = b (p v₁ - (dot (p u) (p v₁)) p u) + c (p v₂ - (dot (p u) (p v₂)) p u)`!
    -- TAKE `dot (p target)` OF BOTH SIDES!!
    -- LHS: `(t_k / √(1 + s²)) * s * dot (p target) e₁ > 0` (since `dot (p target) e₁ = rt > 0`, `t_k > 0`, `s > 0`)!!
    -- RHS: `b * (dot (p target) (p v₁) - dot (p u) (p v₁) * dot (p target) (p u)) + c * (...)`!
    -- Wait: rewrite `dot (p target) (p v₁) - dot (p u) (p v₁) * dot (p target) (p u)`:
    -- That's `(dot (p target) (p v₁) - dot (p target) (p u)) + (1 - dot (p u) (p v₁)) * dot (p target) (p u)`!
    -- Not quite, wait: we had `q_u(target) = s' • q_u(v₁) + t' • q_u(v₂)`!
    -- Look! Since `b (p v₁ - (dot (p u) (p v₁)) p u) + c (p v₂ - (dot (p u) (p v₂)) p u) = λ • e₁` with `λ > 0`:
    -- Divide by `λ`: `e₁` is a nonnegative combination of `q_u(v₁)` and `q_u(v₂)`!
    -- Specifically, `q_u(target) = (rt / (1 - dot (p u) (p target)), 0)` is a POSITIVE multiple of `(1, 0) = e₁`!
    -- So `q_u(target) = s' • q_u(v₁) + t' • q_u(v₂)` with `s', t' ≥ 0` and `s' + t' > 0`!
    -- AND by `vfig_support_ineq` on face `f`, `s' + t' ≤ 1`!!
    -- AND taking `dot (p target)` of our identity gives `dot (p target) (p v₁) > dot (p target) (p u)` OR `dot (p target) (p v₂) > dot (p target) (p u)`!!
    -- WHOA!! THAT PIGEONHOLE RAY PROOF IS SO SHORT AND 100% ELEMENTARY!!
    have hmesh := hullFaces_boundaryMesh hs hnc hc hball
    -- For each `k : ℕ`, let `s_k = 1 / (k + 1 : ℝ)` and `y_k = normalize(p u + s_k • e₁)`.
    let yk : ℕ → Dir := fun k =>
      let s := (1 : ℝ) / (k + 1 : ℝ)
      smul3 (Real.sqrt (1 + s ^ 2))⁻¹ (add3 (p u) (smul3 s e₁))
    have hyk_unit : ∀ k : ℕ, dot (yk k) (yk k) = 1 := by
      intro k
      set s := (1 : ℝ) / (k + 1 : ℝ)
      have hpos : 0 < 1 + s ^ 2 := by positivity
      have hr : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hpos.le
      have hyk_def : yk k = smul3 (Real.sqrt (1 + s ^ 2))⁻¹ (add3 (p u) (smul3 s e₁)) := rfl
      have hpu_e1 : dot (p u) e₁ = 0 := (dot_comm (p u) e₁).trans h1u
      have hadd_sq : dot (add3 (p u) (smul3 s e₁)) (add3 (p u) (smul3 s e₁)) = 1 + s ^ 2 := by
        rw [dot_add_left, dot_add_right, dot_add_right, dot_self_eq_one hs u,
          dot_smul_right, hpu_e1, dot_smul_left, h1u, dot_smul_left, dot_smul_right, h11]
        ring
      rw [hyk_def, dot_smul_left, dot_smul_right, hadd_sq]
      have hmul : (Real.sqrt (1 + s ^ 2))⁻¹ * ((Real.sqrt (1 + s ^ 2))⁻¹ * (1 + s ^ 2)) =
          (1 + s ^ 2) / (Real.sqrt (1 + s ^ 2) ^ 2) := by ring
      rw [hmul, hsq, div_self hpos.ne']
    -- Every ray `yk k` hits `frontier (hull p)`, hence some face `f_k ∈ hullFaces p`!
    have hray_hit : ∀ k : ℕ, ∃ (t : ℝ) (f : Face), 0 < t ∧ f ∈ hullFaces p ∧
        flat p f (smul3 t (yk k)) false := by
      intro k
      have hK : hull p ⊆ Metric.closedBall (0 : E3) 1 := by
        apply convexHull_min _ (convex_closedBall _ _)
        rintro _ ⟨i, rfl⟩
        simp [Metric.mem_closedBall, norm_toLp_eq_one (dot_self_eq_one hs i)]
      let g : ℝ → E3 := fun s => (c + |s|) • (toLp 2 (yk k) : E3)
      have hcont : Continuous g := (continuous_const.add continuous_abs).smul continuous_const
      have h0 : (0 : ℝ) ∈ g ⁻¹' hull p := by
        apply hball
        simp [g, Metric.mem_closedBall, norm_smul, norm_toLp_eq_one (hyk_unit k), abs_of_pos hc]
      have h2 : (2 : ℝ) ∉ g ⁻¹' hull p := by
        intro hh
        have h := hK hh
        have hle1 : |c + 2| ≤ 1 := by
          simpa [g, Metric.mem_closedBall, norm_smul, norm_toLp_eq_one (hyk_unit k)] using h
        linarith [(abs_le.mp hle1).2]
      obtain ⟨s, hs'⟩ := nonempty_frontier_iff.mpr
        (show (g ⁻¹' hull p).Nonempty ∧ g ⁻¹' hull p ≠ Set.univ from
          ⟨⟨0, h0⟩, fun h => h2 (h ▸ Set.mem_univ _)⟩)
      have hfr : g s ∈ frontier (hull p) := hcont.frontier_preimage_subset _ hs'
      obtain ⟨f, hf, hflat⟩ := hmesh.covers _ hfr
      exact ⟨c + |s|, f, add_pos_of_pos_of_nonneg hc (abs_nonneg s), hf, hflat⟩
    choose tk fk htk_pos hfk_mem hfk_flat using hray_hit
    -- By pigeonhole (`Finite.exists_infinite_fiber`), some face `f` is hit for infinitely many `k`!
    -- Even simpler: `hullFaces p` is finite, so there is `f ∈ hullFaces p` such that `∀ N : ℕ, ∃ k ≥ N, fk k = f`!
    have hex_inf : ∃ f ∈ hullFaces p, ∀ N : ℕ, ∃ k ≥ N, fk k = f := by
      by_contra hall
      push Not at hall
      choose N hN using hall
      let M := ((hullFaces p).toFinset.attach.sup fun x => N x.1 (List.mem_toFinset.mp x.2))
      have hfkM := hfk_mem M
      have hleM : N (fk M) hfkM ≤ M := by
        have hmem : (⟨fk M, List.mem_toFinset.mpr hfkM⟩ : {x // x ∈ (hullFaces p).toFinset}) ∈
            (hullFaces p).toFinset.attach := Finset.mem_attach _ _
        exact Finset.le_sup (f := fun x : {x // x ∈ (hullFaces p).toFinset} => N x.1 (List.mem_toFinset.mp x.2)) hmem
      exact hN (fk M) hfkM M hleM rfl
    obtain ⟨f, hf_mem, hinf⟩ := hex_inf
    -- First show `u ∈ faceToFinset f`!
    -- Since `f ∈ hullFaces p`, `f` has a supporting normal `n_f`, height `h_f > 0` with `dot n_f (p f.i) = h_f`.
    obtain ⟨S, hF, hfS⟩ := (mem_hullFaces_iff p f).mp hf_mem
    obtain ⟨hnf_u, hlef, hSf⟩ := facetNormal_spec hF
    have hhf_pos : 0 < facetHeight p S hF :=
      hc.trans_le (facet_height_bounds hs hnc hc hball hF.1 hnf_u hlef hSf).1
    have hsubS := (facetFan_face_card_three hF hfS).2
    have hcard3f := (facetFan_face_card_three hF hfS).1
    have hu_in_f : u ∈ faceToFinset f := by
      -- For every `k` with `fk k = f`, `tk k • yk k` is a convex combination of `p f.1, p f.2.1, p f.2.2`,
      -- AND `tk k ≥ c` (since `closedBall 0 c ⊆ hull p` and `tk k • yk k ∈ frontier (hull p)`, wait:
      -- we have `dot (p u) (tk k • yk k) = tk k / √(1 + s_k^2)` and `dot (p u) (p x) ≤ 1`!).
      -- Actually, if `u ∉ faceToFinset f`, let `M := max (dot (p u) (p f.1)) (max (dot (p u) (p f.2.1)) (dot (p u) (p f.2.2))) < 1`!
      -- Then for EVERY `k` with `fk k = f`, `dot (p u) (tk k • yk k) ≤ M`!
      -- Wait: `tk k` is `≥ c`, NOT necessarily close to 1... WAIT: `tk k • yk k` IS close to `p u`!
      -- Why? Because `dot (p u) (yk k) = 1 / √(1 + s_k^2) → 1`, AND `p u ∈ hull p`, so what is `tk k`?
      -- Even easier: `tk k` satisfies `dot n_f (tk k • yk k) = h_f`, so `tk k * dot n_f (yk k) = h_f`!
      -- No, we want `tk k → 1`! Why is `tk k ≥ 1 - ε`?
      -- Wait: `yk k = (p u + s_k e₁) / √(1 + s_k²)`.
      -- Since `0 ∈ hull p` and `p u ∈ hull p`, actually `closedBall 0 c ⊆ hull p` and `p u ∈ hull p`!
      -- So the convex hull of `{p u} ∪ closedBall 0 c` is contained in `hull p`!
      -- In particular, for `λ = c / (c + s_k) ∈ (0, 1)`, the point
      -- `z_k := λ • p u + (1 - λ) • (c • e₁) = (c / (c + s_k)) • (p u + s_k • e₁) = (c √(1 + s_k²) / (c + s_k)) • yk k`
      -- LIES IN `hull p`!!
      -- OMG!! CHECK THAT!!
      -- `c • e₁ ∈ closedBall 0 c ⊆ hull p` and `p u ∈ hull p`!
      -- So `z_k = (c / (c + s_k)) • p u + (s_k / (c + s_k)) • (c • e₁) ∈ hull p`!!
      -- And `z_k` is on the ray `ℝ_{>0} (yk k)` at distance `r_k = c √(1 + s_k²) / (c + s_k) → 1` as `s_k → 0`!!
      -- Since `tk k • yk k` is on the supporting plane `(n_f, h_f)` and `z_k ∈ hull p`,
      -- `dot n_f z_k ≤ h_f = dot n_f (tk k • yk k)`, so `r_k ≤ tk k` (since `dot n_f (yk k) > 0`)!!
      -- Therefore `dot (p u) (tk k • yk k) = tk k / √(1 + s_k²) ≥ r_k / √(1 + s_k²) = c / (c + s_k) → 1`!!
      -- Contradiction with `dot (p u) (tk k • yk k) ≤ M < 1`!!
      by_contra hu_not
      have hne1 : f.1 ≠ u := fun h => hu_not (by simp [faceToFinset, h])
      have hne2 : f.2.1 ≠ u := fun h => hu_not (by simp [faceToFinset, h])
      have hne3 : f.2.2 ≠ u := fun h => hu_not (by simp [faceToFinset, h])
      have hd1 : dot (p u) (p f.1) < 1 :=
        unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs f.1) (hnc u f.1 hne1.symm)
      have hd2 : dot (p u) (p f.2.1) < 1 :=
        unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs f.2.1) (hnc u f.2.1 hne2.symm)
      have hd3 : dot (p u) (p f.2.2) < 1 :=
        unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs f.2.2) (hnc u f.2.2 hne3.symm)
      let M := max (dot (p u) (p f.1)) (max (dot (p u) (p f.2.1)) (dot (p u) (p f.2.2)))
      have hM_lt : M < 1 := max_lt hd1 (max_lt hd2 hd3)
      -- Pick `N : ℕ` large enough that `c / (c + 1 / (N + 1)) > M`!
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c * (1 - M)))
      obtain ⟨k, hkN, hfk_eq⟩ := hinf N
      let sk := (1 : ℝ) / (k + 1 : ℝ)
      have hsk_pos : 0 < sk := by positivity
      -- Show `z_k ∈ hull p` where `z_k = (c / (c + sk)) • (p u + sk • e₁)`.
      have hce1 : c • (toLp 2 e₁ : E3) ∈ hull p := by
        apply hball
        simp [Metric.mem_closedBall, norm_smul, norm_toLp_eq_one h11, abs_of_pos hc]
      have hpu_hull : (toLp 2 (p u) : E3) ∈ hull p := subset_convexHull ℝ _ ⟨u, rfl⟩
      have hcs_pos : 0 < c + sk := by positivity
      have hzk_hull : (c / (c + sk)) • (toLp 2 (p u) : E3) + (sk / (c + sk)) • (c • (toLp 2 e₁ : E3)) ∈ hull p :=
        convex_convexHull ℝ _ hpu_hull hce1
          (div_nonneg hc.le hcs_pos.le) (div_nonneg hsk_pos.le hcs_pos.le)
          (by rw [← add_div, div_self hcs_pos.ne'])
      -- Evaluate `dot (facetNormal p S hF)` on `z_k` and on `tk k • yk k`.
      have hflat_k := hfk_flat k
      rw [hfk_eq] at hflat_k
      obtain ⟨a0, b0, c0, ⟨ha0, hb0, hc0⟩, hs0, hxk⟩ := hflat_k
      have hdot_mix : ∀ d : Dir, dot d (smul3 (tk k) (yk k)) =
          a0 * dot d (p f.1) + b0 * dot d (p f.2.1) + c0 * dot d (p f.2.2) := by
        intro d; simp only [dot, Fin.sum_univ_three, hxk]; ring
      have hnf_tk : dot (facetNormal p S hF) (smul3 (tk k) (yk k)) = facetHeight p S hF := by
        rw [hdot_mix, (hSf f.1).mp (hsubS (by simp [faceToFinset])),
          (hSf f.2.1).mp (hsubS (by simp [faceToFinset])),
          (hSf f.2.2).mp (hsubS (by simp [faceToFinset]))]
        linear_combination facetHeight p S hF * hs0
      have hnf_yk_pos : 0 < dot (facetNormal p S hF) (yk k) := by
        rw [dot_smul_right] at hnf_tk
        have := htk_pos k
        nlinarith
      have hnf_zk_le : dot (facetNormal p S hF) (smul3 (c / (c + sk)) (add3 (p u) (smul3 sk e₁))) ≤
          facetHeight p S hF := by
        let lf : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 (facetNormal p S hF) : E3)).toLinearMap
        have hsub_h : hull p ⊆ {z : E3 | lf z ≤ facetHeight p S hF} := by
          apply convexHull_min _ (convex_halfSpace_le lf.isLinear _)
          rintro _ ⟨i, rfl⟩
          change ⟪(toLp 2 (facetNormal p S hF) : E3), (toLp 2 (p i) : E3)⟫ ≤ facetHeight p S hF
          rw [inner_toLp_eq_dot]; exact hlef i
        have hle_zk := hsub_h hzk_hull
        change ⟪(toLp 2 (facetNormal p S hF) : E3),
          (c / (c + sk)) • (toLp 2 (p u) : E3) + (sk / (c + sk)) • (c • (toLp 2 e₁ : E3))⟫ ≤
          facetHeight p S hF at hle_zk
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_toLp_eq_dot, inner_toLp_eq_dot] at hle_zk
        simp only [dot_smul_right, dot_add_right]
        have hrew : c / (c + sk) * (dot (facetNormal p S hF) (p u) + sk * dot (facetNormal p S hF) e₁) =
            c / (c + sk) * dot (facetNormal p S hF) (p u) + sk / (c + sk) * (c * dot (facetNormal p S hF) e₁) := by
          ring
        rw [hrew]; exact hle_zk
      -- Relate `add3 (p u) (smul3 sk e₁) = smul3 (√(1 + sk^2)) (yk k)`!
      have hrk_pos : 0 < Real.sqrt (1 + sk ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hyk_eq : add3 (p u) (smul3 sk e₁) = smul3 (Real.sqrt (1 + sk ^ 2)) (yk k) := by
        funext j; simp only [yk, smul3, sk]; field_simp [hrk_pos.ne']
      rw [hyk_eq, dot_smul_right, dot_smul_right] at hnf_zk_le
      rw [dot_smul_right] at hnf_tk
      have htk_ge : c / (c + sk) * Real.sqrt (1 + sk ^ 2) ≤ tk k := by
        nlinarith
      -- Now evaluate `dot (p u) (smul3 (tk k) (yk k))` two ways!
      have hpu_le : dot (p u) (smul3 (tk k) (yk k)) ≤ M := by
        rw [hdot_mix (p u)]
        have h1 : dot (p u) (p f.1) ≤ M := le_max_left _ _
        have h2 : dot (p u) (p f.2.1) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have h3 : dot (p u) (p f.2.2) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        nlinarith
      have hpu_eq : dot (p u) (smul3 (tk k) (yk k)) = tk k / Real.sqrt (1 + sk ^ 2) := by
        simp only [yk, dot_smul_right, dot_add_right, dot_self_eq_one hs u, dot_comm (p u) e₁, h1u, sk]
        field_simp [hrk_pos.ne']; ring
      have hpu_ge : c / (c + sk) ≤ dot (p u) (smul3 (tk k) (yk k)) := by
        rw [hpu_eq, le_div_iff₀ hrk_pos]
        exact htk_ge
      -- But `c / (c + sk) > M`!
      have hM_lt_cs : M < c / (c + sk) := by
        rw [lt_div_iff₀ hcs_pos]
        have hk1 : (N : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : N < k + 1)
        have hsk_lt : sk < c * (1 - M) := by
          dsimp [sk]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have h1 : 1 / (c * (1 - M)) < (k : ℝ) + 1 := lt_trans hN hk1
          have hcm : 0 < c * (1 - M) := mul_pos hc (sub_pos.mpr hM_lt)
          rwa [div_lt_iff₀ hcm, mul_comm] at h1
        have hM_lt1 : M * sk < c * (1 - M) := by
          by_cases hM0 : M ≤ 0
          · nlinarith only [mul_pos hc (sub_pos.mpr hM_lt), mul_nonpos_of_nonpos_of_nonneg hM0 hsk_pos.le]
          · nlinarith only [hM0, hM_lt, hsk_pos, hsk_lt]
        linarith
      linarith
    -- Now pick ANY `k` with `fk k = f` (e.g. from `hinf 0`)!
    obtain ⟨k, _, hfk_eq⟩ := hinf 0
    have hflat_k := hfk_flat k
    rw [hfk_eq] at hflat_k
    obtain ⟨a0, b0, c0, ⟨ha0, hb0, hc0⟩, hs0, hxk⟩ := hflat_k
    -- `f` has vertices `u` and two other vertices `v₁, v₂ ∈ linkVerts F u`!
    have htF : faceToFinset f ∈ F :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf_mem, rfl⟩)
    -- Extract the two weights `w₁, w₂` on the two non-`u` vertices `v₁, v₂` of `f`!
    -- Even easier: we don't even need to reorder `f`! Just write the identity for ALL 3 corners of `f`!
    have hmix : ∀ d : Dir, dot d (smul3 (tk k) (yk k)) =
        a0 * dot d (p f.1) + b0 * dot d (p f.2.1) + c0 * dot d (p f.2.2) := by
      intro d; simp only [dot, Fin.sum_univ_three, hxk]; ring
    let sk := (1 : ℝ) / (k + 1 : ℝ)
    have hsk_pos : 0 < sk := by positivity
    have hrk_pos : 0 < Real.sqrt (1 + sk ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have htk_pos' : 0 < tk k := htk_pos k
    have hyk_def : yk k = smul3 (Real.sqrt (1 + sk ^ 2))⁻¹ (add3 (p u) (smul3 sk e₁)) := rfl
    have hdot_u : dot (p u) (smul3 (tk k) (yk k)) = tk k / Real.sqrt (1 + sk ^ 2) := by
      rw [hyk_def, dot_smul_right, dot_smul_right, dot_add_right, dot_self_eq_one hs u,
        dot_smul_right, dot_comm (p u) e₁, h1u]
      ring
    have hdot_e1 : dot e₁ (smul3 (tk k) (yk k)) = tk k * sk / Real.sqrt (1 + sk ^ 2) := by
      rw [hyk_def, dot_smul_right, dot_smul_right, dot_add_right, h1u, dot_smul_right, h11]
      ring
    have hdot_e2 : dot e₂ (smul3 (tk k) (yk k)) = 0 := by
      have h21 : dot e₂ e₁ = 0 := (dot_comm e₂ e₁).trans h12
      rw [hyk_def, dot_smul_right, dot_smul_right, dot_add_right, h2u, dot_smul_right, h21]
      ring
    have hte1 : dot e₁ (p target) = rt := by
      have h1 : dot wt (p target) = dot wt wt := by
        simp only [wt, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
          dot_self_eq_one hs u, dot_comm (p target) (p u)]; ring
      simp only [e₁, dot_smul_left, h1]
      have hsq : rt ^ 2 = dot wt wt := Real.sq_sqrt hwt_pos.le
      field_simp [hrt.ne']; linarith
    have hte2 : dot e₂ (p target) = 0 := by
      have hpt : p target = add3 (smul3 rt e₁) (smul3 (dot (p u) (p target)) (p u)) := by
        funext j; simp only [add3, smul3, e₁, wt, sub3]; field_simp [hrt.ne']; ring
      have h21 : dot e₂ e₁ = 0 := (dot_comm e₂ e₁).trans h12
      rw [hpt]; change dot e₂ (add3 (smul3 rt e₁) (smul3 (dot (p u) (p target)) (p u))) = 0
      rw [dot_add_right, dot_smul_right, h21, dot_smul_right, h2u]; ring
    have hdt_eq : dot (p target) (smul3 (tk k) (yk k)) =
        rt * (tk k * sk / Real.sqrt (1 + sk ^ 2)) +
        dot (p target) (p u) * (tk k / Real.sqrt (1 + sk ^ 2)) := by
      have h := onb_dot h11 h22 (dot_self_eq_one hs u) h12 h1u h2u (p target) (smul3 (tk k) (yk k))
      rw [hte1, hte2, hdot_e1, hdot_e2, hdot_u, dot_comm (p u) (p target)] at h
      linarith
    have hlam_pos : 0 < tk k * sk / Real.sqrt (1 + sk ^ 2) := by positivity
    set lam := tk k * sk / Real.sqrt (1 + sk ^ 2)
    have hdt_pos : 0 < 1 - dot (p u) (p target) :=
      sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs target) (hnc u target hne))
    -- Note that `a0 * (1 - dot (p u) (p f.1)) + b0 * (1 - dot (p u) (p f.2.1)) + c0 * (1 - dot (p u) (p f.2.2))`
    -- equals `1 - tk k / √(1 + sk^2)`!
    -- Prove directly that `1 - tk k / √(1 + sk^2) ≤ lam * (1 - dot (p u) (p target)) / rt`
    -- using `dot (facetNormal p S hF) (p target) ≤ facetHeight p S hF`!
    have hnf_u : dot (facetNormal p S hF) (p u) = facetHeight p S hF := (hSf u).mp (hsubS hu_in_f)
    have hnf_t_le : dot (facetNormal p S hF) (p target) ≤ facetHeight p S hF := hlef target
    have hnf_tk : dot (facetNormal p S hF) (smul3 (tk k) (yk k)) = facetHeight p S hF := by
      rw [hmix, (hSf f.1).mp (hsubS (by simp [faceToFinset])),
        (hSf f.2.1).mp (hsubS (by simp [faceToFinset])),
        (hSf f.2.2).mp (hsubS (by simp [faceToFinset]))]
      linear_combination facetHeight p S hF * hs0
    -- Expand `dot n_f (p target)` and `dot n_f (tk k • yk k)` in `(e₁, e₂, p u)`!
    have hnf_t_exp := onb_dot h11 h22 (dot_self_eq_one hs u) h12 h1u h2u (facetNormal p S hF) (p target)
    rw [hte1, hte2, dot_comm (p u) (facetNormal p S hF), hnf_u] at hnf_t_exp
    have hnf_tk_exp := onb_dot h11 h22 (dot_self_eq_one hs u) h12 h1u h2u (facetNormal p S hF) (smul3 (tk k) (yk k))
    rw [hdot_e1, hdot_e2, hdot_u, dot_comm (p u) (facetNormal p S hF), hnf_u, hnf_tk] at hnf_tk_exp
    -- From `hnf_t_exp` & `hnf_t_le`: `dot e₁ n_f * rt ≤ h_f * (1 - dot (p u) (p target))`!
    -- From `hnf_tk_exp`: `dot e₁ n_f * lam = h_f * (1 - tk k / √(1 + sk^2))`!
    have hkey_le : (1 - tk k / Real.sqrt (1 + sk ^ 2)) * rt ≤ lam * (1 - dot (p u) (p target)) := by
      have h1 : dot e₁ (facetNormal p S hF) * rt ≤ facetHeight p S hF * (1 - dot (p u) (p target)) := by
        linarith only [hnf_t_exp, hnf_t_le]
      have h2 : dot e₁ (facetNormal p S hF) * lam = facetHeight p S hF * (1 - tk k / Real.sqrt (1 + sk ^ 2)) := by
        linarith only [hnf_tk_exp]
      nlinarith only [h1, h2, hhf_pos, hrt, hlam_pos]
    -- Now compute `∑ w_i * (dot (p target) (p f_i) - dot (p target) (p u)) > 0`!
    have hrt_sq : rt ^ 2 = 1 - (dot (p target) (p u)) ^ 2 := by
      have hsq : rt ^ 2 = dot wt wt := Real.sq_sqrt hwt_pos.le
      rw [hsq]
      simp only [wt, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
        dot_self_eq_one hs target, dot_self_eq_one hs u, dot_comm (p u) (p target)]; ring
    have hgain_pos : dot (p target) (p u) < dot (p target) (smul3 (tk k) (yk k)) := by
      rw [hdt_eq]
      -- Need `dot (p target) (p u) * (1 - tk k / √(1 + sk^2)) < rt * lam`!
      by_cases hd0 : dot (p target) (p u) ≤ 0
      · have h1m : 0 ≤ 1 - tk k / Real.sqrt (1 + sk ^ 2) := by
          have hle1 : dot (p u) (smul3 (tk k) (yk k)) ≤ 1 := by
            rw [hmix]
            have hle_all : ∀ j : Fin 11, dot (p u) (p j) ≤ 1 := fun j => by
              by_cases hj : j = u
              · rw [hj, dot_self_eq_one hs u]
              · exact (unit_dot_lt_one_of_ne (dot_self_eq_one hs u) (dot_self_eq_one hs j) (hnc u j (Ne.symm hj))).le
            nlinarith only [ha0, hb0, hc0, hs0, hle_all f.1, hle_all f.2.1, hle_all f.2.2]
          linarith
        nlinarith only [hd0, h1m, hrt, hlam_pos, mul_pos hrt hlam_pos]
      · push Not at hd0
        have hmul : dot (p target) (p u) * ((1 - tk k / Real.sqrt (1 + sk ^ 2)) * rt) ≤
            dot (p target) (p u) * (lam * (1 - dot (p u) (p target))) :=
          mul_le_mul_of_nonneg_left hkey_le hd0.le
        have hdiff_pos : 0 < lam * (rt ^ 2 - dot (p target) (p u) * (1 - dot (p u) (p target))) := by
          apply mul_pos hlam_pos
          rw [hrt_sq, dot_comm (p u) (p target)]
          have hlt1 : dot (p target) (p u) < 1 :=
            unit_dot_lt_one_of_ne (dot_self_eq_one hs target) (dot_self_eq_one hs u) (hnc target u hne.symm)
          nlinarith only [hlt1]
        nlinarith only [hmul, hdiff_pos, hrt]
    rw [hmix (p target)] at hgain_pos
    have hex_corner : (dot (p target) (p u) < dot (p target) (p f.1)) ∨
                      (dot (p target) (p u) < dot (p target) (p f.2.1)) ∨
                      (dot (p target) (p u) < dot (p target) (p f.2.2)) := by
      by_contra h; push Not at h
      have h1 := mul_le_mul_of_nonneg_left h.1 ha0
      have h2 := mul_le_mul_of_nonneg_left h.2.1 hb0
      have h3 := mul_le_mul_of_nonneg_left h.2.2 hc0
      have hsum : a0 * dot (p target) (p u) + b0 * dot (p target) (p u) + c0 * dot (p target) (p u) =
          dot (p target) (p u) := by linear_combination dot (p target) (p u) * hs0
      linarith only [hsum, hgain_pos, h1, h2, h3]
    have hadj_corner : ∀ w ∈ faceToFinset f, dot (p target) (p u) < dot (p target) (p w) →
        adj F u w := by
      intro w hwf hgt
      have hwu : w ≠ u := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      apply hadj_of_lv w
      simp only [linkVerts, mem_biUnion, mem_filter]
      exact ⟨faceToFinset f, ⟨htF, hu_in_f⟩, mem_erase.mpr ⟨hwu, hwf⟩⟩
    rcases hex_corner with h1' | h2' | h3'
    · exact ⟨f.1, hadj_corner f.1 (by simp [faceToFinset]) h1', h1'⟩
    · exact ⟨f.2.1, hadj_corner f.2.1 (by simp [faceToFinset]) h2', h2'⟩
    · exact ⟨f.2.2, hadj_corner f.2.2 (by simp [faceToFinset]) h3', h3'⟩

/-- Condition 4a of `SimplicialSphere`: the 1-skeleton of `listToTriangulation (hullFaces p)`
is connected! -/
theorem hullFaces_connected {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    ∀ u v : Fin 11, Relation.ReflTransGen (adj (listToTriangulation (hullFaces p))) u v := by
  intro u v
  -- Strong induction on the number of vertices with strictly larger `dot (p v)` than `u`!
  classical
  let rank : Fin 11 → ℕ := fun x =>
    (Finset.univ.filter (fun z : Fin 11 => dot (p v) (p x) < dot (p v) (p z))).card
  suffices h : ∀ k : ℕ, ∀ x : Fin 11, rank x = k →
      Relation.ReflTransGen (adj (listToTriangulation (hullFaces p))) x v from
    h (rank u) u rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hrx
    by_cases hxv : x = v
    · subst hxv; exact Relation.ReflTransGen.refl
    · obtain ⟨w, hadj_xw, hlt⟩ := exists_ascent_neighbor hs hnc hc hball hxv
      have hsub : Finset.univ.filter (fun z : Fin 11 => dot (p v) (p w) < dot (p v) (p z)) ⊂
                  Finset.univ.filter (fun z : Fin 11 => dot (p v) (p x) < dot (p v) (p z)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ z, lt_trans hlt (mem_filter.mp hz).2⟩, ?_⟩
        intro heq
        have hw_in : w ∈ Finset.univ.filter (fun z : Fin 11 => dot (p v) (p x) < dot (p v) (p z)) :=
          mem_filter.mpr ⟨mem_univ w, hlt⟩
        rw [← heq] at hw_in
        exact lt_irrefl _ (mem_filter.mp hw_in).2
      have hlt_rank : rank w < k := hrx ▸ Finset.card_lt_card hsub
      exact Relation.ReflTransGen.head hadj_xw (ih (rank w) hlt_rank w rfl)

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_link_single_cycle
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_connected
