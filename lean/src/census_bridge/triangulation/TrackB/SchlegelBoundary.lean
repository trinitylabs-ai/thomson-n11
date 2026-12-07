import census_bridge.triangulation.TrackB.SchlegelCore

/-!
# Track B, Step 5b (Boundary Vertices): Interior Projection & Boundary Angle Sum
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
/-- Every vertex `j ∉ sd.S₀` projects strictly to the positive side of every boundary edge of `sd.S₀`. -/
theorem schlegel_strict_int {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) :
    ∀ (j : Fin 11), j ∉ sd.S₀ →
      ∀ (a b : Fin 11), a ∈ sd.S₀ → b ∈ sd.S₀ → a ≠ b →
        (∀ x ∈ sd.S₀, x ≠ a → x ≠ b → 0 < det2 (sd.π₂ a) (sd.π₂ b) (sd.π₂ x)) →
        IsFacetBoundaryEdge sd.S₀ sd.hF₀ {a, b} →
        0 < det2 (sd.π₂ a) (sd.π₂ b) (sd.π₂ j) := by
  classical
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set δ := sd.δ
  have hδ_pos : 0 < δ := sd.hδ_pos
  set O := sd.O
  have hn₀O : dot n₀ O = h₀ + δ := sd.hn₀O
  have hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') O < facetHeight p S' hF' := sd.hO_neg
  have hD_pos : ∀ i : Fin 11, 0 < dot n₀ (sub3 O (p i)) := fun i => by
    simp only [dot_sub_right, hn₀O]; linarith [hle₀ i]
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hπ₂_S₀ : ∀ i ∈ S₀, π₂ i = facetCoord2 e₁ e₂ (p i) := fun i hi => by
    have hDi : dot n₀ (sub3 O (p i)) = δ := by
      simp only [dot_sub_right, hn₀O, (hS₀ i).mp hi]; ring
    have hsch : schlegel3 n₀ O δ (p i) = p i := by
      funext k; simp only [schlegel3, hDi, div_self hδ_pos.ne', add3, sub3, smul3]; ring
    change facetCoord2 e₁ e₂ (schlegel3 n₀ O δ (p i)) = facetCoord2 e₁ e₂ (p i)
    rw [hsch]
  intro j hjNotS₀ a b haS₀ hbS₀ hab hposS₀ hbd
  -- Use the unique adjacent facet `S' ≠ S₀` sharing the boundary edge `{a, b}`!
  obtain ⟨S', ⟨hF', hS'_ne, haS', hbS'⟩, _⟩ :=
    boundary_edge_unique_adjacent_facet hs hnc hc hball hF₀ hab haS₀ hbS₀ hbd
  obtain ⟨hn', hle', hS'⟩ := facetNormal_spec hF'
  set n' := facetNormal p S' hF'; set h' := facetHeight p S' hF'
  -- Pick `w ∈ S₀ \ {a, b}` (so `0 < det2 (π₂ a) (π₂ b) (π₂ w)` and `dot n' (p w) < h'`).
  have hw_ex : ∃ w ∈ S₀, w ≠ a ∧ w ≠ b := by
    have hsub : ({a, b} : Finset (Fin 11)) ⊆ S₀ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < (S₀ \ {a, b}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]
      have := hF₀.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hm := mem_sdiff.mp hw
    exact ⟨w, hm.1, fun h' => hm.2 (by simp [h']), fun h' => hm.2 (by simp [h'])⟩
  obtain ⟨w, hwS₀, hwa, hwb⟩ := hw_ex
  have hw_not_S' : w ∉ S' := fun hwS' => hS'_ne (facet_eq_of_face_subset (f := (a, b, w)) hs hnc hc hball hF' hF₀
    (by simp only [faceToFinset]; rw [Finset.card_insert_of_notMem, Finset.card_pair hwb.symm]
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hwa.symm⟩)
    (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption))
  have hnw_lt : dot n' (p w) < h' := lt_of_le_of_ne (hle' w) (fun h'' => hw_not_S' ((hS' w).mpr h''))
  -- On the plane `dot n₀ x = h₀`, `dot n' (x - p a)` is a negative multiple of `det2 (π₂ a) (π₂ b) (facetCoord2 e₁ e₂ x)`!
  -- Evaluate `dot n' (schlegel3 n₀ O δ (p j) - p a) < 0`!
  have hnj_sch : dot n' (schlegel3 n₀ O δ (p j)) < h' := by
    -- `schlegel3 n₀ O δ (p j)` is a strict convex combination of `O` and `p j`!
    -- Because `dot n₀ (p j) < h₀`, so `δ < dot n₀ (O - p j)`, hence `λ = δ / D(p j) ∈ (0, 1)`!
    have hDj_gt : δ < dot n₀ (sub3 O (p j)) := by
      simp only [dot_sub_right, hn₀O]
      have hltj : dot n₀ (p j) < h₀ := lt_of_le_of_ne (hle₀ j) (fun h'' => hjNotS₀ ((hS₀ j).mpr h''))
      linarith
    let lam := δ / dot n₀ (sub3 O (p j))
    have hlam0 : 0 < lam := div_pos hδ_pos (hD_pos j)
    have hlam1 : lam < 1 := (div_lt_one (hD_pos j)).mpr hDj_gt
    have hdot_sch : dot n' (schlegel3 n₀ O δ (p j)) = (1 - lam) * dot n' O + lam * dot n' (p j) := by
      simp only [schlegel3, lam, dot_add_right, dot_smul_right, dot_sub_right]; ring
    rw [hdot_sch]
    have hO' := hO_neg S' hF' hS'_ne
    have hj' := hle' j
    nlinarith only [hlam0, hlam1, hO', hj']
  -- Compare `dot n' (x - p a)` and `det2 (π₂ a) (π₂ b) (facetCoord2 e₁ e₂ x)` for `x = p w` and `x = schlegel3 (p j)`!
  have hlin_rel : ∀ x : Dir, dot n₀ x = h₀ →
      (dot n' (p w) - h') * det2 (π₂ a) (π₂ b) (facetCoord2 e₁ e₂ x) =
      (dot n' x - h') * det2 (π₂ a) (π₂ b) (π₂ w) := by
    intro x hx
    rw [hπ₂_S₀ a haS₀, hπ₂_S₀ b hbS₀, hπ₂_S₀ w hwS₀]
    -- In `(e₁, e₂)`, `n'` restricted to `n₀⊥` is `⊥ (q_b - q_a)`, so `(dot e₁ n') (x₁ - a₁) + (dot e₂ n') (x₂ - a₂)`
    -- is proportional to `det2 q_a q_b q_x`!
    have hna' : dot n' (p a) = h' := (hS' a).mp haS'
    have hnb' : dot n' (p b) = h' := (hS' b).mp hbS'
    have hexp_diff : ∀ z : Dir, dot n₀ z = h₀ →
        dot n' z - h' = dot e₁ n' * (dot e₁ z - dot e₁ (p a)) + dot e₂ n' * (dot e₂ z - dot e₂ (p a)) := by
      intro z hz
      have h1 := onb_dot h11 h22 hn₀_u h12 h1n h2n n' z
      have h2 := onb_dot h11 h22 hn₀_u h12 h1n h2n n' (p a)
      rw [hz] at h1
      rw [(hS₀ a).mp haS₀, hna'] at h2
      linarith
    have hba_zero : dot e₁ n' * (dot e₁ (p b) - dot e₁ (p a)) + dot e₂ n' * (dot e₂ (p b) - dot e₂ (p a)) = 0 := by
      have := hexp_diff (p b) ((hS₀ b).mp hbS₀); rw [hnb', sub_self] at this; linarith
    rw [hexp_diff (p w) ((hS₀ w).mp hwS₀), hexp_diff x hx]
    simp only [det2, facetCoord2]
    linear_combination
      (dot e₁ (p w) - dot e₁ (p a)) * (dot e₂ x - dot e₂ (p a)) * hba_zero -
      (dot e₂ (p w) - dot e₂ (p a)) * (dot e₁ x - dot e₁ (p a)) * hba_zero
  have hplane_j : dot n₀ (schlegel3 n₀ O δ (p j)) = h₀ := by
    simp only [schlegel3, dot_add_right, dot_smul_right, hn₀O]
    have hsub : dot n₀ (sub3 (p j) O) = -dot n₀ (sub3 O (p j)) := by simp only [dot_sub_right]; ring
    rw [hsub]; field_simp [(hD_pos j).ne']; ring
  have hrel := hlin_rel (schlegel3 n₀ O δ (p j)) hplane_j
  have hrel' : (dot n' (p w) - h') * det2 (π₂ a) (π₂ b) (π₂ j) =
      (dot n' (schlegel3 n₀ O δ (p j)) - h') * det2 (π₂ a) (π₂ b) (π₂ w) := hrel
  have hpos_w := hposS₀ w hwS₀ hwa hwb
  nlinarith only [hrel', hnw_lt, hnj_sch, hpos_w]

set_option maxHeartbeats 1500000 in
/-- Fan path characterization for a boundary vertex `v ∈ sd.S₀` inside `sd.F₀`. -/
theorem schlegel_boundary_fan_path {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) (v : Fin 11) (hvS₀ : v ∈ sd.S₀) :
    ∃ (a_next a_prev : Fin 11) (pLen : ℕ) (_hp : 1 ≤ pLen) (P : Fin (pLen + 1) ↪ Fin 11),
      a_next = P ⟨0, by omega⟩ ∧ a_prev = P ⟨pLen, by omega⟩ ∧
      0 < det2 (sd.π₂ v) (sd.π₂ a_next) (sd.π₂ a_prev) ∧
      (∀ j : Fin 11, j ∉ sd.S₀ → 0 < det2 (sd.π₂ v) (sd.π₂ a_next) (sd.π₂ j)) ∧
      (∀ idx : Fin (pLen + 1), P idx ∈ sd.S₀ ∧ P idx ≠ v) ∧
      (∀ z ∈ linkVerts (listToTriangulation (hullFaces p)) v, z ∈ sd.S₀ → ∃ idx : Fin (pLen + 1), P idx = z) ∧
      (sd.F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) =
        Finset.univ.image (fun r : Fin pLen => ({P ⟨r.val, by omega⟩, P ⟨r.val + 1, by omega⟩} : Finset (Fin 11))) ∧
      ∑ t ∈ sd.F₀.filter (fun t => v ∈ t), triAngle sd.π₂ t v =
        posAngle (sub2 (sd.π₂ a_next) (sd.π₂ v)) (sub2 (sd.π₂ a_prev) (sd.π₂ v)) := by
  classical
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set δ := sd.δ
  have hδ_pos : 0 < δ := sd.hδ_pos
  set O := sd.O
  have hn₀O : dot n₀ O = h₀ + δ := sd.hn₀O
  have hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') O < facetHeight p S' hF' := sd.hO_neg
  have hD_pos : ∀ i : Fin 11, 0 < dot n₀ (sub3 O (p i)) := fun i => by
    simp only [dot_sub_right, hn₀O]; linarith [hle₀ i]
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hπ₂_S₀ : ∀ i ∈ S₀, π₂ i = facetCoord2 e₁ e₂ (p i) := fun i hi => by
    have hDi : dot n₀ (sub3 O (p i)) = δ := by
      simp only [dot_sub_right, hn₀O, (hS₀ i).mp hi]; ring
    have hsch : schlegel3 n₀ O δ (p i) = p i := by
      funext k; simp only [schlegel3, hDi, div_self hδ_pos.ne', add3, sub3, smul3]; ring
    change facetCoord2 e₁ e₂ (schlegel3 n₀ O δ (p i)) = facetCoord2 e₁ e₂ (p i)
    rw [hsch]
  have hπ₂_strict_int := schlegel_strict_int hs hnc hc hball sd
  have hnd₀ : L₀.Nodup := facetRest_nodup hF₀
  have hmem_L₀ : ∀ z ∈ L₀, z ≠ v₀ := fun z hz => ((mem_facetRest hF₀).mp hz).2
  have hfan₀ : ∀ f, f ∈ facetFan p S₀ hF₀ ↔ ∃ (k : ℕ) (hk : k + 1 < L₀.length), f = (v₀, L₀[k], L₀[k + 1]) :=
    fun _ => mem_fanFromBase_iff
  have hpos_base₀ : ∀ {r s : ℕ} (hr : r < L₀.length) (hs' : s < L₀.length), r < s →
      0 < det2 (π₂ v₀) (π₂ L₀[r]) (π₂ L₀[s]) := by
    intro r s hr hs' hrs
    rw [hπ₂_S₀ v₀ hv₀S₀, hπ₂_S₀ _ (hL₀_mem hr).1, hπ₂_S₀ _ (hL₀_mem hs').1]
    exact facet_det2_pos_base hs hnc hc hball hF₀ hr hs' hrs
  have hpos_three₀ : ∀ {r s u : ℕ} (hr : r < L₀.length) (hs' : s < L₀.length) (hu : u < L₀.length),
      r < s → s < u → 0 < det2 (π₂ L₀[r]) (π₂ L₀[s]) (π₂ L₀[u]) := by
    intro r s u hr hs' hu hrs hsu
    rw [hπ₂_S₀ _ (hL₀_mem hr).1, hπ₂_S₀ _ (hL₀_mem hs').1, hπ₂_S₀ _ (hL₀_mem hu).1]
    exact facet_det2_pos_three hs hnc hc hball hF₀ hr hs' hu hrs hsu
  by_cases hv0 : v = v₀
  · subst hv0
    -- `P = L₀` (`pLen = L₀.length - 1 ≥ 1`), `a_next = L₀[0]`, `a_prev = L₀[L₀.length - 1]`!
    set pLen := L₀.length - 1
    have hp : 1 ≤ pLen := by omega
    let P : Fin (pLen + 1) ↪ Fin 11 :=
      ⟨fun idx => L₀[idx.val]'(by omega), fun i j hij => by
        have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
        exact Fin.ext (by simpa using this)⟩
    refine ⟨L₀[0]'(by omega), L₀[L₀.length - 1]'(by omega), pLen, hp, P, rfl,
      by simp [P, pLen], hpos_base₀ (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro j hjNot
      apply hπ₂_strict_int j hjNot v₀ (L₀[0]'(by omega)) hv₀S₀
        (hL₀_mem (by omega)).1
        (hL₀_mem (by omega)).2.symm
      · intro x hxS₀ hxv hx0
        have hxL : x ∈ L₀ := (mem_facetRest hF₀).mpr ⟨hxS₀, hxv⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxL
        have hm0 : 0 < m := by
          by_contra h0; exact hx0 (by congr; omega)
        exact hpos_base₀ (by omega) hm hm0
      · left; exact ⟨by change 0 < L₀.length; omega, rfl⟩
    · intro idx; exact hL₀_mem (by have := idx.isLt; omega)
    · intro z hz_lv hzS₀
      have hzv : z ≠ v₀ := by
        simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
        obtain ⟨_, _, hze⟩ := hz_lv; exact (mem_erase.mp hze).1
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hzS₀, hzv⟩)
      have hm' : m < L₀.length := hm
      exact ⟨⟨m, by omega⟩, rfl⟩
    · ext e; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t, ⟨ht0, _⟩, rfl⟩
        simp only [F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map] at ht0
        obtain ⟨f, hf, rfl⟩ := ht0
        obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
        refine ⟨⟨r, by omega⟩, ?_⟩
        rw [faceToFinset, Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hL₀_mem (by omega)).2.symm, (hL₀_mem hr).2.symm⟩)]
        rfl
      · rintro ⟨r, rfl⟩
        have hrlt := r.isLt
        refine ⟨faceToFinset (v₀, L₀[r.val]'(by omega), L₀[r.val + 1]'(by omega)), ⟨?_, by simp [faceToFinset]⟩, ?_⟩
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (hfan₀ _).mpr ⟨r.val, by omega, rfl⟩, rfl⟩)
        · rw [faceToFinset, Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hL₀_mem (by omega)).2.symm, (hL₀_mem (by omega)).2.symm⟩)]
          rfl
    · -- Sum of angles of `F₀` at `v₀` via `sector_path_angle_sum`!
      have hF₀_all : F₀.filter (fun t => v₀ ∈ t) =
          Finset.univ.image (fun r : Fin pLen => faceToFinset (v₀, L₀[r.val]'(by omega), L₀[r.val + 1]'(by omega))) := by
        ext t; simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨ht0, _⟩
          simp only [F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map] at ht0
          obtain ⟨f, hf, rfl⟩ := ht0; obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
          exact ⟨⟨r, by omega⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (hfan₀ _).mpr ⟨r.val, by omega, rfl⟩, rfl⟩),
            by simp [faceToFinset]⟩
      have hinj_r : Set.InjOn (fun r : Fin pLen => faceToFinset (v₀, L₀[r.val]'(by omega), L₀[r.val + 1]'(by omega))) ↑(Finset.univ : Finset (Fin pLen)) := by
        intro r₁ _ r₂ _ heq
        dsimp only at heq
        have h1 : L₀[r₁.val]'(by omega) ∈ faceToFinset (v₀, L₀[r₂.val]'(by omega), L₀[r₂.val + 1]'(by omega)) := by
          rw [← heq]; simp [faceToFinset]
        have h2 : L₀[r₁.val + 1]'(by omega) ∈ faceToFinset (v₀, L₀[r₂.val]'(by omega), L₀[r₂.val + 1]'(by omega)) := by
          rw [← heq]; simp [faceToFinset]
        simp only [faceToFinset, mem_insert, mem_singleton] at h1 h2
        have hA : r₁.val = r₂.val ∨ r₁.val = r₂.val + 1 := by
          rcases h1 with h' | h' | h'
          · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h').elim
          · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r₁.val, by omega⟩) (a₂ := ⟨r₂.val + 1, by omega⟩) h'; simpa using this
        have hB : r₁.val + 1 = r₂.val ∨ r₁.val + 1 = r₂.val + 1 := by
          rcases h2 with h' | h' | h'
          · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h').elim
          · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r₁.val + 1, by omega⟩) (a₂ := ⟨r₂.val, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r₁.val + 1, by omega⟩) (a₂ := ⟨r₂.val + 1, by omega⟩) h'; simpa using this
        exact Fin.ext (by omega)
      rw [hF₀_all, Finset.sum_image hinj_r]
      have hterm : ∀ r : Fin pLen,
          triAngle π₂ (faceToFinset (v₀, L₀[r.val]'(by omega), L₀[r.val + 1]'(by omega))) v₀ =
          posAngle (sub2 (π₂ (P ⟨r.val, by omega⟩)) (π₂ v₀)) (sub2 (π₂ (P ⟨r.val + 1, by omega⟩)) (π₂ v₀)) := by
        intro r
        have hrlt := r.isLt
        simp only [P, Function.Embedding.coeFn_mk]
        apply triAngle_eq_posAngle _ (hpos_base₀ (by omega) (by omega) (by omega))
        rw [faceToFinset, Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hL₀_mem (by omega)).2.symm, (hL₀_mem (by omega)).2.symm⟩)]
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      have hsum := sector_path_angle_sum hp (fun idx => sub2 (π₂ (P idx)) (π₂ v₀))
        (by simpa [det2, sub2, P, pLen] using hpos_base₀ (by omega) (by omega) (by omega))
        (fun r => by simpa [det2, sub2, P] using hpos_base₀ (by omega) (by omega) (by omega))
        (fun r hr0 hrm => by simpa [det2, sub2, P] using hpos_base₀ (by omega) (by omega) hr0)
      simpa [P, pLen] using hsum
  · -- `v = L₀[m]` for some `m < L₀.length`!
    have hvL : v ∈ L₀ := (mem_facetRest hF₀).mpr ⟨hvS₀, hv0⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvL
    by_cases hm0 : m = 0
    · -- `v = L₀[0]`: `pLen = 1`, `P = [L₀[1], v₀]`, `a_next = L₀[1]`, `a_prev = v₀`!
      subst hm0
      have hne_01 : L₀[0] ≠ L₀[1]'(by omega) := fun h' => by
        have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨1, by omega⟩) h'; simp at this
      let P : Fin 2 ↪ Fin 11 :=
        ⟨fun idx => if idx.val = 0 then L₀[1]'(by omega) else v₀,
         fun i j h => by
           fin_cases i <;> fin_cases j <;> simp at h ⊢
           · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h).elim
           · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h.symm).elim⟩
      refine ⟨L₀[1]'(by omega), v₀, 1, le_rfl, P, rfl, rfl,
        by rw [det2_cycle]; exact hpos_base₀ hm (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · intro j hjNot
        apply hπ₂_strict_int j hjNot L₀[0] (L₀[1]'(by omega))
          (hL₀_mem hm).1
          (hL₀_mem (by omega)).1 hne_01
        · intro x hxS₀ hx0 hx1
          by_cases hxv0 : x = v₀
          · subst hxv0; rw [det2_cycle]; exact hpos_base₀ hm (by omega) (by omega)
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hxS₀, hxv0⟩)
            have hr1 : 1 < r := by
              have hne0 : r ≠ 0 := fun h' => hx0 (by subst h'; rfl)
              have hne1 : r ≠ 1 := fun h' => hx1 (by subst h'; rfl)
              omega
            exact hpos_three₀ hm (by omega) hr (by omega) hr1
        · right; left; exact ⟨0, by change 0 + 1 < L₀.length; omega, rfl⟩
      · intro idx; fin_cases idx
        · exact ⟨(hL₀_mem (by omega)).1, hne_01.symm⟩
        · exact ⟨hv₀S₀, (hmem_L₀ _ (List.getElem_mem hm)).symm⟩
      · intro z hz_lv hzS₀
        by_cases hzv0 : z = v₀
        · exact ⟨⟨1, by decide⟩, hzv0.symm⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hzS₀, hzv0⟩)
          have hr_ne0 : r ≠ 0 := by
            intro h0; subst h0
            simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
            obtain ⟨_, _, hze⟩ := hz_lv; exact (mem_erase.mp hze).1 rfl
          have hr_eq1 : r = 1 := by
            by_contra hr1
            -- `{L₀[0], L₀[r]}` with `1 < r` is a non-adjacent chord of `S₀` not containing `v₀`!
            have hedge : ({L₀[0], L₀[r]} : Finset (Fin 11)) ∈ edges F := by
              simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
              obtain ⟨t, ⟨htF, h0t⟩, hre⟩ := hz_lv
              rw [mem_edges_iff]
              exact ⟨t, htF, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact h0t; exact (mem_erase.mp hre).2,
                Finset.card_pair (mem_erase.mp hre).1.symm⟩
            obtain ⟨t, htF, hsub, _⟩ := mem_edges_iff.mp hedge
            simp only [F, listToTriangulation, List.mem_toFinset, List.mem_map] at htF
            obtain ⟨g, hg, rfl⟩ := htF
            obtain ⟨S', hF', hgS'⟩ := (mem_hullFaces_iff p g).mp hg
            have hnotbd : ¬ IsFacetBoundaryEdge S₀ hF₀ {L₀[0], L₀[r]} := by
              dsimp only [IsFacetBoundaryEdge]
              have hL_def : (facetRest p S₀ hF₀).length = L₀.length := rfl
              rintro (⟨h0, heq⟩ | ⟨k, hk, heq⟩ | ⟨hm', heq⟩)
              · have : facetBase S₀ hF₀ ∈ ({L₀[0], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h' | h'
                · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
              · have h0_in : L₀[0] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                have hr_in : L₀[r] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                simp only [mem_insert, mem_singleton] at h0_in hr_in
                have hA : 0 = k ∨ 0 = k + 1 := by
                  rcases h0_in with h' | h'
                  · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                  · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                have hB : r = k ∨ r = k + 1 := by
                  rcases hr_in with h' | h'
                  · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                  · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                have hcontra : ∀ a b k : ℕ, (a = k ∨ a = k + 1) → (b = k ∨ b = k + 1) → a = 0 → 1 < b → False := by intros; omega
                exact hcontra 0 r k hA hB rfl (by omega)
              · have : facetBase S₀ hF₀ ∈ ({L₀[0], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h' | h'
                · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
            have hSeq := nonadjacent_chord_unique_facet hs hnc hc hball hF₀ hF'
              (fun h' => hr_ne0 (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))
              (hL₀_mem hm).1 (hL₀_mem hr).1
              ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_self _ _)))
              ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_of_mem (mem_singleton_self _))))
              hnotbd
            subst hSeq
            rcases fan_edge_cases hF₀ hgS' hsub (Finset.card_pair (fun h' => hr_ne0 (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))) with hbd | ⟨k, _, hk2, hpeq⟩
            · exact hnotbd hbd
            · have : facetBase S₀ hF₀ ∈ ({L₀[0], L₀[r]} : Finset (Fin 11)) := by rw [hpeq]; simp
              simp only [mem_insert, mem_singleton] at this
              rcases this with h' | h'
              · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
              · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
          subst hr_eq1; exact ⟨⟨0, by decide⟩, rfl⟩
      · have hF₀_eq : F₀.filter (fun t => L₀[0] ∈ t) = {faceToFinset (v₀, L₀[0], L₀[1]'(by omega))} := by
          ext t; simp only [mem_filter, mem_singleton, F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨⟨f, hf, rfl⟩, h0t⟩
            obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
            simp only [faceToFinset, mem_insert, mem_singleton] at h0t
            rcases h0t with h' | h' | h'
            · exact (hmem_L₀ _ (List.getElem_mem hm) h').elim
            · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r, by omega⟩) h'
              simp at this; subst this; rfl
            · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r + 1, hr⟩) h'
              simp at this
          · rintro rfl
            exact ⟨⟨_, (hfan₀ _).mpr ⟨0, by omega, rfl⟩, rfl⟩, by simp [faceToFinset]⟩
        rw [hF₀_eq, Finset.image_singleton]
        ext e; simp only [mem_singleton, mem_image, mem_univ, true_and]
        constructor
        · rintro rfl; refine ⟨⟨0, by decide⟩, ?_⟩
          ext x; simp only [P, faceToFinset, mem_erase, mem_insert, mem_singleton]; dsimp
          constructor
          · rintro (rfl | rfl)
            · exact ⟨hne_01.symm, Or.inr (Or.inr rfl)⟩
            · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · right; rfl
            · exact (hne rfl).elim
            · left; rfl
        · rintro ⟨r, rfl⟩; fin_cases r
          ext x; simp only [P, faceToFinset, mem_erase, mem_insert, mem_singleton]; dsimp
          constructor
          · rintro (rfl | rfl)
            · exact ⟨hne_01.symm, Or.inr (Or.inr rfl)⟩
            · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · right; rfl
            · exact (hne rfl).elim
            · left; rfl
      · have hF₀_eq : F₀.filter (fun t => L₀[0] ∈ t) = {faceToFinset (v₀, L₀[0], L₀[1]'(by omega))} := by
          ext t; simp only [mem_filter, mem_singleton, F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨⟨f, hf, rfl⟩, h0t⟩
            obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
            simp only [faceToFinset, mem_insert, mem_singleton] at h0t
            rcases h0t with h' | h' | h'
            · exact (hmem_L₀ _ (List.getElem_mem hm) h').elim
            · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r, by omega⟩) h'
              simp at this; subst this; rfl
            · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨0, hm⟩) (a₂ := ⟨r + 1, hr⟩) h'
              simp at this
          · rintro rfl
            exact ⟨⟨_, (hfan₀ _).mpr ⟨0, by omega, rfl⟩, rfl⟩, by simp [faceToFinset]⟩
        rw [hF₀_eq, Finset.sum_singleton]
        apply triAngle_eq_posAngle _ (by rw [det2_cycle]; exact hpos_base₀ hm (by omega) (by omega))
        ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · right; rfl
          · exact (hne rfl).elim
          · left; rfl
        · rintro (rfl | rfl)
          · exact ⟨hne_01.symm, Or.inr (Or.inr rfl)⟩
          · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
    · by_cases hml : m = L₀.length - 1
      · -- `v = L₀[L₀.length - 1]`: `pLen = 1`, `P = [v₀, L₀[m - 1]]`, `a_next = v₀`, `a_prev = L₀[m - 1]`!
        have hm1 : 1 ≤ m := by omega
        have hne_mm1 : L₀[m] ≠ L₀[m - 1]'(by omega) := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨m - 1, by omega⟩) h'; simp at this; omega
        let P : Fin 2 ↪ Fin 11 :=
          ⟨fun idx => if idx.val = 0 then v₀ else L₀[m - 1]'(by omega),
           fun i j h => by
             fin_cases i <;> fin_cases j <;> simp at h ⊢
             · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h.symm).elim
             · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h).elim⟩
        refine ⟨v₀, L₀[m - 1]'(by omega), 1, le_rfl, P, rfl, rfl,
          by rw [det2_rot2]; exact hpos_base₀ (by omega) hm (by omega), ?_, ?_, ?_, ?_, ?_⟩
        · intro j hjNot
          apply hπ₂_strict_int j hjNot L₀[m] v₀
            ((mem_facetRest hF₀).mp (List.getElem_mem hm)).1 hv₀S₀ (hmem_L₀ _ (List.getElem_mem hm))
          · intro x hxS₀ hxm hxv0
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hxS₀, hxv0⟩)
            have hrm : r < m := by
              have hne_m : r ≠ m := fun h' => hxm (by subst h'; rfl)
              have hr' : r < L₀.length := hr
              omega
            rw [det2_rot2]; exact hpos_base₀ hr hm hrm
          · right; right; refine ⟨by change 0 < L₀.length; omega, ?_⟩
            change ({L₀[m], v₀} : Finset (Fin 11)) = {L₀[L₀.length - 1], v₀}
            simp only [hml]
        · intro idx; fin_cases idx
          · exact ⟨hv₀S₀, (hmem_L₀ _ (List.getElem_mem hm)).symm⟩
          · exact ⟨(hL₀_mem (by omega)).1, hne_mm1.symm⟩
        · intro z hz_lv hzS₀
          by_cases hzv0 : z = v₀
          · exact ⟨⟨0, by decide⟩, hzv0.symm⟩
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hzS₀, hzv0⟩)
            have hr_nem : r ≠ m := by
              intro h0; subst h0
              simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
              obtain ⟨_, _, hze⟩ := hz_lv; exact (mem_erase.mp hze).1 rfl
            have hr_eq : r = m - 1 := by
              by_contra hrm1
              have hedge : ({L₀[m], L₀[r]} : Finset (Fin 11)) ∈ edges F := by
                simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
                obtain ⟨t, ⟨htF, hmt⟩, hre⟩ := hz_lv
                rw [mem_edges_iff]
                exact ⟨t, htF, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hmt; exact (mem_erase.mp hre).2,
                  Finset.card_pair (mem_erase.mp hre).1.symm⟩
              obtain ⟨t, htF, hsub, _⟩ := mem_edges_iff.mp hedge
              simp only [F, listToTriangulation, List.mem_toFinset, List.mem_map] at htF
              obtain ⟨g, hg, rfl⟩ := htF
              obtain ⟨S', hF', hgS'⟩ := (mem_hullFaces_iff p g).mp hg
              have hnotbd : ¬ IsFacetBoundaryEdge S₀ hF₀ {L₀[m], L₀[r]} := by
                dsimp only [IsFacetBoundaryEdge]
                have hL_def : (facetRest p S₀ hF₀).length = L₀.length := rfl
                rintro (⟨h0, heq⟩ | ⟨k, hk, heq⟩ | ⟨hm', heq⟩)
                · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h' | h'
                  · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                  · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
                · have hm_in : L₀[m] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                  have hr_in : L₀[r] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                  simp only [mem_insert, mem_singleton] at hm_in hr_in
                  have hA : m = k ∨ m = k + 1 := by
                    rcases hm_in with h' | h'
                    · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                    · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                  have hB : r = k ∨ r = k + 1 := by
                    rcases hr_in with h' | h'
                    · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                    · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                  have hcontra : ∀ a b k : ℕ, (a = k ∨ a = k + 1) → (b = k ∨ b = k + 1) → b + 1 < a → False := by intros; omega
                  exact hcontra m r k hA hB (by omega)
                · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h' | h'
                  · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                  · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
              have hSeq := nonadjacent_chord_unique_facet hs hnc hc hball hF₀ hF'
                (fun h' => hr_nem (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))
                (hL₀_mem hm).1 (hL₀_mem hr).1
                ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_self _ _)))
                ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_of_mem (mem_singleton_self _))))
                hnotbd
              subst hSeq
              rcases fan_edge_cases hF₀ hgS' hsub (Finset.card_pair (fun h' => hr_nem (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))) with hbd | ⟨k, _, hk2, hpeq⟩
              · exact hnotbd hbd
              · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [hpeq]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h' | h'
                · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
            subst hr_eq; exact ⟨⟨1, by decide⟩, rfl⟩
        · have hF₀_eq : F₀.filter (fun t => L₀[m] ∈ t) = {faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m])} := by
            ext t; simp only [mem_filter, mem_singleton, F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨⟨f, hf, rfl⟩, hmt⟩
              obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
              simp only [faceToFinset, mem_insert, mem_singleton] at hmt
              rcases hmt with h' | h' | h'
              · exact (hmem_L₀ _ (List.getElem_mem hm) h').elim
              · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, by omega⟩) h'
                simp at this; omega
              · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r + 1, hr⟩) h'
                simp at this
                have hr_eq : r = m - 1 := by omega
                subst hr_eq
                have heq1 : m - 1 + 1 = m := by omega
                simp only [heq1]
            · rintro rfl
              have heq1 : m - 1 + 1 = m := by omega
              exact ⟨⟨_, (hfan₀ _).mpr ⟨m - 1, by omega, by simp only [heq1]⟩, rfl⟩, by simp [faceToFinset]⟩
          rw [hF₀_eq, Finset.image_singleton]
          ext e; simp only [mem_singleton, mem_image, mem_univ, true_and]
          constructor
          · rintro rfl; refine ⟨⟨0, by decide⟩, ?_⟩
            ext x; simp only [P, faceToFinset, mem_erase, mem_insert, mem_singleton]; dsimp
            constructor
            · rintro (rfl | rfl)
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
              · exact ⟨hne_mm1.symm, Or.inr (Or.inl rfl)⟩
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · left; rfl
              · right; rfl
              · exact (hne rfl).elim
          · rintro ⟨r, rfl⟩; fin_cases r
            ext x; simp only [P, faceToFinset, mem_erase, mem_insert, mem_singleton]; dsimp
            constructor
            · rintro (rfl | rfl)
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
              · exact ⟨hne_mm1.symm, Or.inr (Or.inl rfl)⟩
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · left; rfl
              · right; rfl
              · exact (hne rfl).elim
        · have hF₀_eq : F₀.filter (fun t => L₀[m] ∈ t) = {faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m])} := by
            ext t; simp only [mem_filter, mem_singleton, F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨⟨f, hf, rfl⟩, hmt⟩
              obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
              simp only [faceToFinset, mem_insert, mem_singleton] at hmt
              rcases hmt with h' | h' | h'
              · exact (hmem_L₀ _ (List.getElem_mem hm) h').elim
              · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, by omega⟩) h'
                simp at this; omega
              · have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r + 1, hr⟩) h'
                simp at this
                have hr_eq : r = m - 1 := by omega
                subst hr_eq
                have heq1 : m - 1 + 1 = m := by omega
                simp only [heq1]
            · rintro rfl
              have heq1 : m - 1 + 1 = m := by omega
              exact ⟨⟨_, (hfan₀ _).mpr ⟨m - 1, by omega, by simp only [heq1]⟩, rfl⟩, by simp [faceToFinset]⟩
          rw [hF₀_eq, Finset.sum_singleton]
          apply triAngle_eq_posAngle _ (by rw [det2_rot2]; exact hpos_base₀ (by omega) hm (by omega))
          ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hne, rfl | rfl | rfl⟩
            · left; rfl
            · right; rfl
            · exact (hne rfl).elim
          · rintro (rfl | rfl)
            · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
            · exact ⟨hne_mm1.symm, Or.inr (Or.inl rfl)⟩
      · -- `1 ≤ m` and `m + 1 < L₀.length`: `pLen = 2`, `P = [L₀[m+1], v₀, L₀[m-1]]`!
        have hm1 : 1 ≤ m := by omega
        have hm2 : m + 1 < L₀.length := by omega
        have hne_mp : L₀[m] ≠ L₀[m + 1] := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨m + 1, hm2⟩) h'; simp at this
        have hne_mm : L₀[m] ≠ L₀[m - 1]'(by omega) := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨m - 1, by omega⟩) h'; simp at this; omega
        have hne_pm : L₀[m + 1] ≠ L₀[m - 1]'(by omega) := fun h' => by
          have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m + 1, hm2⟩) (a₂ := ⟨m - 1, by omega⟩) h'; simp at this; omega
        let P : Fin 3 ↪ Fin 11 :=
          ⟨fun idx => match idx with | ⟨0, _⟩ => L₀[m + 1] | ⟨1, _⟩ => v₀ | ⟨2, _⟩ => L₀[m - 1]'(by omega),
           fun i j h => by
             fin_cases i <;> fin_cases j <;> simp at h ⊢
             · exact (hmem_L₀ _ (List.getElem_mem hm2) h).elim
             · exact (hne_pm h).elim
             · exact (hmem_L₀ _ (List.getElem_mem hm2) h.symm).elim
             · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h.symm).elim
             · exact (hne_pm h.symm).elim
             · exact (hmem_L₀ _ (List.getElem_mem (by omega)) h).elim⟩
        have hF₀_eq : F₀.filter (fun t => L₀[m] ∈ t) =
            {faceToFinset (v₀, L₀[m], L₀[m + 1]), faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m])} := by
          ext t; simp only [mem_filter, mem_insert, mem_singleton, F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨⟨f, hf, rfl⟩, hmt⟩
            obtain ⟨r, hr, rfl⟩ := (hfan₀ f).mp hf
            simp only [faceToFinset, mem_insert, mem_singleton] at hmt
            rcases hmt with h' | h' | h'
            · exact (hmem_L₀ _ (List.getElem_mem hm) h').elim
            · left
              have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, by omega⟩) h'
              simp at this; subst this; rfl
            · right
              have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r + 1, hr⟩) h'
              simp at this
              have hr_eq : r = m - 1 := by omega
              subst hr_eq
              have heq1 : m - 1 + 1 = m := by omega
              simp only [heq1]
          · rintro (rfl | rfl)
            · exact ⟨⟨_, (hfan₀ _).mpr ⟨m, hm2, rfl⟩, rfl⟩, by simp [faceToFinset]⟩
            · have heq1 : m - 1 + 1 = m := by omega
              exact ⟨⟨_, (hfan₀ _).mpr ⟨m - 1, by omega, by simp only [heq1]⟩, rfl⟩, by simp [faceToFinset]⟩
        refine ⟨L₀[m + 1], L₀[m - 1]'(by omega), 2, by decide, P, rfl, rfl,
          by rw [det2_cycle]; exact hpos_three₀ (by omega) hm hm2 (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
        · intro j hjNot
          apply hπ₂_strict_int j hjNot L₀[m] L₀[m + 1]
            ((mem_facetRest hF₀).mp (List.getElem_mem hm)).1
            ((mem_facetRest hF₀).mp (List.getElem_mem hm2)).1 hne_mp
          · intro x hxS₀ hxm hxm1
            by_cases hxv0 : x = v₀
            · subst hxv0; rw [det2_cycle]; exact hpos_base₀ hm hm2 (by omega)
            · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hxS₀, hxv0⟩)
              have hrm : r ≠ m := fun h' => hxm (by subst h'; rfl)
              have hrm1 : r ≠ m + 1 := fun h' => hxm1 (by subst h'; rfl)
              rcases lt_or_gt_of_ne hrm with hlt | hgt
              · rw [det2_cycle]; exact hpos_three₀ hr hm hm2 hlt (by omega)
              · exact hpos_three₀ hm hm2 hr (by omega) (by omega)
          · right; left; exact ⟨m, hm2, rfl⟩
        · intro idx; fin_cases idx
          · exact ⟨(hL₀_mem hm2).1, hne_mp.symm⟩
          · exact ⟨hv₀S₀, (hmem_L₀ _ (List.getElem_mem hm)).symm⟩
          · exact ⟨(hL₀_mem (by omega)).1, hne_mm.symm⟩
        · intro z hz_lv hzS₀
          by_cases hzv0 : z = v₀
          · exact ⟨⟨1, by decide⟩, hzv0.symm⟩
          · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((mem_facetRest hF₀).mpr ⟨hzS₀, hzv0⟩)
            have hr_nem : r ≠ m := by
              intro h0; subst h0
              simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
              obtain ⟨_, _, hze⟩ := hz_lv; exact (mem_erase.mp hze).1 rfl
            have hr_adj : r = m + 1 ∨ r = m - 1 := by
              by_contra hnot; push Not at hnot
              have hgap : m + 1 < r ∨ r + 1 < m := by omega
              have hedge : ({L₀[m], L₀[r]} : Finset (Fin 11)) ∈ edges F := by
                simp only [linkVerts, mem_biUnion, mem_filter] at hz_lv
                obtain ⟨t, ⟨htF, hmt⟩, hre⟩ := hz_lv
                rw [mem_edges_iff]
                exact ⟨t, htF, fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hmt; exact (mem_erase.mp hre).2,
                  Finset.card_pair (mem_erase.mp hre).1.symm⟩
              obtain ⟨t, htF, hsub, _⟩ := mem_edges_iff.mp hedge
              simp only [F, listToTriangulation, List.mem_toFinset, List.mem_map] at htF
              obtain ⟨g, hg, rfl⟩ := htF
              obtain ⟨S', hF', hgS'⟩ := (mem_hullFaces_iff p g).mp hg
              have hnotbd : ¬ IsFacetBoundaryEdge S₀ hF₀ {L₀[m], L₀[r]} := by
                dsimp only [IsFacetBoundaryEdge]
                have hL_def : (facetRest p S₀ hF₀).length = L₀.length := rfl
                rintro (⟨h0, heq⟩ | ⟨k, hk, heq⟩ | ⟨hm', heq⟩)
                · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h' | h'
                  · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                  · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
                · have hm_in : L₀[m] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                  have hr_in : L₀[r] ∈ ({(facetRest p S₀ hF₀)[k], (facetRest p S₀ hF₀)[k + 1]} : Finset (Fin 11)) := by rw [← heq]; simp
                  simp only [mem_insert, mem_singleton] at hm_in hr_in
                  have hA : m = k ∨ m = k + 1 := by
                    rcases hm_in with h' | h'
                    · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                    · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                  have hB : r = k ∨ r = k + 1 := by
                    rcases hr_in with h' | h'
                    · left; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k, by omega⟩) h'; simpa using this
                    · right; have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨r, hr⟩) (a₂ := ⟨k + 1, hk⟩) h'; simpa using this
                  have hcontra : ∀ a b k : ℕ, (a = k ∨ a = k + 1) → (b = k ∨ b = k + 1) → (a + 1 < b ∨ b + 1 < a) → False := by intros; omega
                  exact hcontra m r k hA hB hgap
                · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [heq]; simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h' | h'
                  · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                  · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
              have hSeq := nonadjacent_chord_unique_facet hs hnc hc hball hF₀ hF'
                (fun h' => hr_nem (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))
                (hL₀_mem hm).1 (hL₀_mem hr).1
                ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_self _ _)))
                ((facetFan_face_card_three hF' hgS').2 (hsub (mem_insert_of_mem (mem_singleton_self _))))
                hnotbd
              subst hSeq
              rcases fan_edge_cases hF₀ hgS' hsub (Finset.card_pair (fun h' => hr_nem (by have := List.nodup_iff_injective_getElem.mp hnd₀ (a₁ := ⟨m, hm⟩) (a₂ := ⟨r, hr⟩) h'; simpa using this.symm))) with hbd | ⟨k, _, hk2, hpeq⟩
              · exact hnotbd hbd
              · have : facetBase S₀ hF₀ ∈ ({L₀[m], L₀[r]} : Finset (Fin 11)) := by rw [hpeq]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h' | h'
                · exact hmem_L₀ _ (List.getElem_mem hm) h'.symm
                · exact hmem_L₀ _ (List.getElem_mem hr) h'.symm
            rcases hr_adj with rfl | rfl
            · exact ⟨⟨0, by decide⟩, rfl⟩
            · exact ⟨⟨2, by decide⟩, rfl⟩
        · rw [hF₀_eq, Finset.image_insert, Finset.image_singleton]
          ext e; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
          have her1 : (faceToFinset (v₀, L₀[m], L₀[m + 1])).erase L₀[m] = {L₀[m + 1], v₀} := by
            ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · right; rfl
              · exact (hne rfl).elim
              · left; rfl
            · rintro (rfl | rfl)
              · exact ⟨hne_mp.symm, Or.inr (Or.inr rfl)⟩
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
          have her2 : (faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m])).erase L₀[m] = {v₀, L₀[m - 1]'(by omega)} := by
            ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · left; rfl
              · right; rfl
              · exact (hne rfl).elim
            · rintro (rfl | rfl)
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
              · exact ⟨hne_mm.symm, Or.inr (Or.inl rfl)⟩
          rw [her1, her2]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨⟨0, by decide⟩, rfl⟩
            · exact ⟨⟨1, by decide⟩, rfl⟩
          · rintro ⟨r, rfl⟩; fin_cases r
            · left; rfl
            · right; rfl
        · have hne_t : faceToFinset (v₀, L₀[m], L₀[m + 1]) ≠ faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m]) := by
            intro heq
            have : L₀[m + 1] ∈ faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m]) := by rw [← heq]; simp [faceToFinset]
            simp only [faceToFinset, mem_insert, mem_singleton] at this
            rcases this with h' | h' | h'
            · exact hmem_L₀ _ (List.getElem_mem hm2) h'
            · exact hne_pm h'
            · exact hne_mp h'.symm
          rw [hF₀_eq, Finset.sum_pair hne_t]
          have her1 : (faceToFinset (v₀, L₀[m], L₀[m + 1])).erase L₀[m] = {L₀[m + 1], v₀} := by
            ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · right; rfl
              · exact (hne rfl).elim
              · left; rfl
            · rintro (rfl | rfl)
              · exact ⟨hne_mp.symm, Or.inr (Or.inr rfl)⟩
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
          have her2 : (faceToFinset (v₀, L₀[m - 1]'(by omega), L₀[m])).erase L₀[m] = {v₀, L₀[m - 1]'(by omega)} := by
            ext x; simp only [faceToFinset, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩
              · left; rfl
              · right; rfl
              · exact (hne rfl).elim
            · rintro (rfl | rfl)
              · exact ⟨(hmem_L₀ _ (List.getElem_mem hm)).symm, Or.inl rfl⟩
              · exact ⟨hne_mm.symm, Or.inr (Or.inl rfl)⟩
          rw [triAngle_eq_posAngle her1 (by rw [det2_cycle]; exact hpos_base₀ hm hm2 (by omega)),
              triAngle_eq_posAngle her2 (by rw [det2_rot2]; exact hpos_base₀ (by omega) hm (by omega))]
          have hsum := sector_path_angle_sum (m := 2) (by decide) (fun idx => sub2 (π₂ (P idx)) (π₂ L₀[m]))
            (by simpa [det2, sub2, P] using (by rw [det2_cycle]; exact hpos_three₀ (by omega) hm hm2 (by omega) (by omega) : 0 < det2 (π₂ L₀[m]) (π₂ L₀[m + 1]) (π₂ L₀[m - 1])))
            (fun r => by
              fin_cases r
              · simpa [det2, sub2, P] using (by rw [det2_cycle]; exact hpos_base₀ hm hm2 (by omega) : 0 < det2 (π₂ L₀[m]) (π₂ L₀[m + 1]) (π₂ v₀))
              · simpa [det2, sub2, P] using (by rw [det2_rot2]; exact hpos_base₀ (by omega) hm (by omega) : 0 < det2 (π₂ L₀[m]) (π₂ v₀) (π₂ L₀[m - 1])))
            (fun r hr0 hrm => by
              have hr1 : r = 1 := by omega
              subst hr1
              simpa [det2, sub2, P] using (by rw [det2_cycle]; exact hpos_base₀ hm hm2 (by omega) : 0 < det2 (π₂ L₀[m]) (π₂ L₀[m + 1]) (π₂ v₀)))
          simpa [Fin.sum_univ_two, P] using hsum

set_option maxHeartbeats 3000000 in
/-- At every boundary vertex `v ∈ sd.S₀`, the angle sum in `F \ F₀` equals the angle sum in `F₀`. -/
theorem schlegel_sum_boundary {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) :
    ∀ v ∈ sd.S₀,
      ∑ t ∈ (listToTriangulation (hullFaces p) \ sd.F₀).filter (fun t => v ∈ t), triAngle sd.π₂ t v =
      ∑ t ∈ sd.F₀.filter (fun t => v ∈ t), triAngle sd.π₂ t v := by
  classical
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set δ := sd.δ
  have hδ_pos : 0 < δ := sd.hδ_pos
  set O := sd.O
  have hn₀O : dot n₀ O = h₀ + δ := sd.hn₀O
  have hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') O < facetHeight p S' hF' := sd.hO_neg
  have hD_pos : ∀ i : Fin 11, 0 < dot n₀ (sub3 O (p i)) := fun i => by
    simp only [dot_sub_right, hn₀O]; linarith [hle₀ i]
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hπ₂_S₀ : ∀ i ∈ S₀, π₂ i = facetCoord2 e₁ e₂ (p i) := fun i hi => by
    have hDi : dot n₀ (sub3 O (p i)) = δ := by
      simp only [dot_sub_right, hn₀O, (hS₀ i).mp hi]; ring
    have hsch : schlegel3 n₀ O δ (p i) = p i := by
      funext k; simp only [schlegel3, hDi, div_self hδ_pos.ne', add3, sub3, smul3]; ring
    change facetCoord2 e₁ e₂ (schlegel3 n₀ O δ (p i)) = facetCoord2 e₁ e₂ (p i)
    rw [hsch]
  have hdet_ne_zero := schlegel_det2_ne_zero hs hnc hc hball sd
  have horient_adj := @schlegel_orient_adj p hs hnc c hc hball sd
  intro v hvS₀
  have hS₀_path := schlegel_boundary_fan_path hs hnc hc hball sd v hvS₀
  obtain ⟨a_next, a_prev, pLen, hpLen, P, ha_next_eq, ha_prev_eq, hdet_span, hmid_det, hP_S₀, hS₀_cover, hF₀_edges, hF₀_sum⟩ := hS₀_path
  rw [hF₀_sum]
  -- Now trace the complementary path of `(F \ F₀).filter (v ∈ ·)` from `a_next` to `a_prev` in the link cycle `cEmb`!
  obtain ⟨d, hd, cEmb, hcEmb_ne, hlink_eq⟩ := hullFaces_link_single_cycle hs hnc hc hball v
  -- Every vertex of `P` is in `linkVerts F v`, hence in `range cEmb`.
  have hP_in_c : ∀ idx : Fin (pLen + 1), ∃ j : Fin d, cEmb j = P idx := by
    intro idx
    have hP_edge : ∃ e ∈ linkEdges F v, P idx ∈ e := by
      by_cases hlast : idx.val < pLen
      · refine ⟨{P ⟨idx.val, by omega⟩, P ⟨idx.val + 1, by omega⟩}, ?_, by simp⟩
        have hmem : ({P ⟨idx.val, by omega⟩, P ⟨idx.val + 1, by omega⟩} : Finset (Fin 11)) ∈
            (F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) := by
          rw [hF₀_edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨idx.val, hlast⟩ : Fin pLen))
        simp only [mem_image, mem_filter] at hmem
        obtain ⟨t, ⟨ht0, hvt⟩, hteq⟩ := hmem
        exact Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨hF₀_sub ht0, hvt⟩, hteq⟩
      · have hidx_eq : idx = ⟨pLen, by omega⟩ := Fin.ext (by dsimp; have := idx.isLt; omega)
        refine ⟨{P ⟨pLen - 1, by omega⟩, P ⟨pLen, by omega⟩}, ?_, by simp only [hidx_eq, mem_insert, mem_singleton, or_true]⟩
        have hmem : ({P ⟨pLen - 1, by omega⟩, P ⟨pLen, by omega⟩} : Finset (Fin 11)) ∈
            (F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) := by
          rw [hF₀_edges]
          refine Finset.mem_image.mpr ⟨⟨pLen - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          have heq1 : pLen - 1 + 1 = pLen := by omega
          simp only [heq1]
        simp only [mem_image, mem_filter] at hmem
        obtain ⟨t, ⟨ht0, hvt⟩, hteq⟩ := hmem
        exact Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨hF₀_sub ht0, hvt⟩, hteq⟩
    obtain ⟨e, he, hPe⟩ := hP_edge
    rw [hlink_eq] at he
    simp only [mem_image, mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    simp only [mem_insert, mem_singleton] at hPe
    rcases hPe with h' | h'
    · exact ⟨j, h'.symm⟩
    · exact ⟨⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h'.symm⟩
  -- Rotate/reverse `cEmb` so that `cRot 0 = a_next` and `cRot 1 = P 1` (so `cRot r = P r` for `0 ≤ r ≤ pLen`
  -- and the complementary path `a_next → ... → a_prev` goes backwards from `0` through `d - 1, ..., pLen`,
  -- i.e. `Q s = cRot ((d - s) % d)` for `s = 0, ..., d - pLen`!).
  obtain ⟨j0, hj0⟩ := hP_in_c ⟨0, by omega⟩
  obtain ⟨j1, hj1⟩ := hP_in_c ⟨1, by omega⟩
  -- `{P 0, P 1}` is a link edge of `v`, so `j1 = (j0 + 1) % d` or `j0 = (j1 + 1) % d`!
  have hj01_adj : j1.val = (j0.val + 1) % d ∨ j0.val = (j1.val + 1) % d := by
    have he : ({P ⟨0, by omega⟩, P ⟨1, by omega⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
      have hmem : ({P ⟨0, by omega⟩, P ⟨1, by omega⟩} : Finset (Fin 11)) ∈
          (F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) := by
        rw [hF₀_edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin pLen))
      simp only [mem_image, mem_filter] at hmem
      obtain ⟨t, ⟨ht0, hvt⟩, hteq⟩ := hmem
      exact Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨hF₀_sub ht0, hvt⟩, hteq⟩
    rw [hlink_eq] at he
    simp only [mem_image, mem_univ, true_and] at he
    obtain ⟨k, hk⟩ := he
    have h0_in : cEmb j0 ∈ ({cEmb k, cEmb ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) := by
      rw [hk, hj0]; simp
    have h1_in : cEmb j1 ∈ ({cEmb k, cEmb ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) := by
      rw [hk, hj1]; simp
    simp only [mem_insert, mem_singleton] at h0_in h1_in
    have hj01_ne : j0 ≠ j1 := fun h => by
      have := P.injective (hj0.symm.trans (by rw [h]; exact hj1))
      simp at this
    rcases h0_in with h0' | h0' <;> rcases h1_in with h1' | h1'
    · exact (hj01_ne ((cEmb.injective h0').trans (cEmb.injective h1').symm)).elim
    · left; rw [cEmb.injective h0', cEmb.injective h1']
    · right; rw [cEmb.injective h0', cEmb.injective h1']
    · exact (hj01_ne ((cEmb.injective h0').trans (cEmb.injective h1').symm)).elim
  -- Build `cRot : Fin d ↪ Fin 11` with `cRot 0 = P 0`, `cRot 1 = P 1`, and same `linkEdges F v`!
  have hex_rot : ∃ cRot : Fin d ↪ Fin 11,
      cRot ⟨0, by omega⟩ = P ⟨0, by omega⟩ ∧
      cRot ⟨1, by omega⟩ = P ⟨1, by omega⟩ ∧
      (∀ i : Fin d, cRot i ≠ v) ∧
      linkEdges F v = Finset.univ.image (fun i : Fin d =>
        ({cRot i, cRot ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11))) := by
    rcases hj01_adj with hfwd | hbwd
    · -- Shift forward: `cRot i = cEmb ((j0 + i) % d)`!
      let sh : Fin d ↪ Fin d :=
        ⟨fun i => ⟨(j0.val + i.val) % d, Nat.mod_lt _ (by omega)⟩, fun i j h => by
          have hval := congrArg Fin.val h; dsimp at hval
          apply Fin.ext
          by_cases h1 : j0.val + i.val < d <;> by_cases h2 : j0.val + j.val < d
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega⟩
      refine ⟨sh.trans cEmb, ?_, ?_, fun i => hcEmb_ne (sh i), ?_⟩
      · simp only [Function.Embedding.trans_apply]
        have : sh ⟨0, by omega⟩ = j0 := Fin.ext (by simp [sh, Nat.mod_eq_of_lt j0.isLt])
        rw [this, hj0]
      · simp only [Function.Embedding.trans_apply]
        have : sh ⟨1, by omega⟩ = j1 := Fin.ext (by dsimp [sh]; exact hfwd.symm)
        rw [this, hj1]
      · rw [hlink_eq]; ext e; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          let k : Fin d := ⟨(i.val + d - j0.val) % d, Nat.mod_lt _ (by omega)⟩
          have hsh_k : sh k = i := Fin.ext (by
            dsimp [sh, k]
            have : (j0.val + (i.val + d - j0.val) % d) % d = i.val := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hadd : j0.val + (i.val + d - j0.val) = i.val + d := by omega
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            exact this)
          have hsh_k1 : sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ = ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by
              dsimp [sh]
              have hk_eq := congrArg Fin.val hsh_k; dsimp [sh] at hk_eq
              calc (j0.val + (k.val + 1) % d) % d
                  = (j0.val % d + ((k.val + 1) % d) % d) % d := Nat.add_mod _ _ _
                _ = (j0.val % d + (k.val + 1) % d) % d := by rw [Nat.mod_mod]
                _ = (j0.val + (k.val + 1)) % d := (Nat.add_mod _ _ _).symm
                _ = ((j0.val + k.val) + 1) % d := by rw [add_assoc]
                _ = ((j0.val + k.val) % d + 1 % d) % d := Nat.add_mod _ _ _
                _ = (i.val % d + 1 % d) % d := by rw [hk_eq, Nat.mod_eq_of_lt i.isLt]
                _ = (i.val + 1) % d := (Nat.add_mod _ _ _).symm)
          refine ⟨k, ?_⟩
          simp only [Function.Embedding.trans_apply, hsh_k, hsh_k1]
        · rintro ⟨k, rfl⟩
          refine ⟨sh k, ?_⟩
          have hsh_k1 : sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ =
              ⟨((sh k).val + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
            dsimp [sh]
            calc (j0.val + (k.val + 1) % d) % d
                = (j0.val % d + ((k.val + 1) % d) % d) % d := Nat.add_mod _ _ _
              _ = (j0.val % d + (k.val + 1) % d) % d := by rw [Nat.mod_mod]
              _ = (j0.val + (k.val + 1)) % d := (Nat.add_mod _ _ _).symm
              _ = ((j0.val + k.val) + 1) % d := by rw [add_assoc]
              _ = ((j0.val + k.val) % d + 1 % d) % d := Nat.add_mod _ _ _
              _ = (((j0.val + k.val) % d) % d + 1 % d) % d := by rw [Nat.mod_mod]
              _ = ((j0.val + k.val) % d + 1) % d := (Nat.add_mod _ _ _).symm)
          simp only [Function.Embedding.trans_apply, hsh_k1]
    · -- Shift backward: `cRot i = cEmb ((j0 + d - i) % d)`!
      let sh : Fin d ↪ Fin d :=
        ⟨fun i => ⟨(j0.val + d - i.val) % d, Nat.mod_lt _ (by omega)⟩, fun i j h => by
          have hval := congrArg Fin.val h; dsimp at hval
          apply Fin.ext
          by_cases h1 : j0.val + d - i.val < d <;> by_cases h2 : j0.val + d - j.val < d
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega⟩
      refine ⟨sh.trans cEmb, ?_, ?_, fun i => hcEmb_ne (sh i), ?_⟩
      · simp only [Function.Embedding.trans_apply]
        have : sh ⟨0, by omega⟩ = j0 := Fin.ext (by simp [sh, Nat.mod_eq_of_lt j0.isLt])
        rw [this, hj0]
      · simp only [Function.Embedding.trans_apply]
        have : sh ⟨1, by omega⟩ = j1 := Fin.ext (by
          dsimp [sh]
          by_cases hj1' : j1.val + 1 < d
          · rw [Nat.mod_eq_of_lt hj1'] at hbwd
            have : j0.val + d - 1 = j1.val + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
          · have hj1d : j1.val + 1 = d := by omega
            rw [hj1d, Nat.mod_self] at hbwd
            rw [hbwd, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        rw [this, hj1]
      · rw [hlink_eq]; ext e; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          let k : Fin d := ⟨(j0.val + d - (i.val + 1) % d) % d, Nat.mod_lt _ (by omega)⟩
          have hsh_k : sh k = ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
            dsimp [sh, k]
            set t := (i.val + 1) % d
            have ht : t < d := Nat.mod_lt _ (by omega)
            by_cases h1 : j0.val + d - t < d
            · rw [Nat.mod_eq_of_lt h1]
              have : j0.val + d - (j0.val + d - t) = t := by omega
              rw [this, Nat.mod_eq_of_lt ht]
            · have hj0' := j0.isLt
              have hmod1 : (j0.val + d - t) % d = j0.val + d - t - d := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod1]
              have : j0.val + d - (j0.val + d - t - d) = t + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht])
          have hsh_k1 : sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ = i := Fin.ext (by
            -- `(sh (k+1)) + 1 ≡ sh k ≡ i + 1 (mod d)`!
            have hstep_mod : ∀ a : Fin d, ((sh ⟨(a.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val + 1) % d = (sh a).val := by
              intro a; dsimp [sh]
              by_cases ha1 : a.val + 1 < d
              · rw [Nat.mod_eq_of_lt ha1]
                have hsub : j0.val + d - (a.val + 1) + 1 = j0.val + d - a.val := by omega
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub]
              · have had : a.val + 1 = d := by omega
                rw [had, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
                have : j0.val + d - a.val = j0.val + 1 := by omega
                rw [this]
            have h1 := hstep_mod k
            rw [hsh_k] at h1
            dsimp only at h1
            -- Now `(x + 1) % d = (i + 1) % d` with `x < d` and `i < d` implies `x = i`!
            set x := (sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val
            have hx : x < d := (sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩).isLt
            have hi' := i.isLt
            by_cases hx1 : x + 1 < d <;> by_cases hi1 : i.val + 1 < d
            · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hi1] at h1; omega
            · rw [Nat.mod_eq_of_lt hx1, show i.val + 1 = d by omega, Nat.mod_self] at h1; omega
            · rw [show x + 1 = d by omega, Nat.mod_self, Nat.mod_eq_of_lt hi1] at h1; omega
            · omega)
          refine ⟨k, ?_⟩
          simp only [Function.Embedding.trans_apply, hsh_k, hsh_k1, Finset.pair_comm]
        · rintro ⟨k, rfl⟩
          have hstep_mod : ((sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val + 1) % d = (sh k).val := by
            dsimp [sh]
            by_cases hk1 : k.val + 1 < d
            · rw [Nat.mod_eq_of_lt hk1]
              have hsub : j0.val + d - (k.val + 1) + 1 = j0.val + d - k.val := by omega
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub]
            · have hkd : k.val + 1 = d := by omega
              rw [hkd, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
              have : j0.val + d - k.val = j0.val + 1 := by omega
              rw [this]
          refine ⟨sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩, ?_⟩
          have h1 : (⟨((sh ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = sh k :=
            Fin.ext hstep_mod
          simp only [Function.Embedding.trans_apply, h1, Finset.pair_comm]
  obtain ⟨cRot, hcRot0, hcRot1, hcRot_ne, hlink_rot⟩ := hex_rot
  -- By induction on `r ≤ pLen`, `cRot r = P r` (since `pLen < d` and each `{P r, P (r+1)}` is a link edge)!
  have hpLen_lt_d : pLen < d := by
    -- `F₀` has `pLen` link edges of `v`, while `F` has `d` link edges of `v`, and `v` also lies in a non-`S₀` face!
    have hcard_F0 : ((F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v)).card = pLen := by
      rw [hF₀_edges, Finset.card_image_of_injOn]
      · exact Finset.card_fin pLen
      · intro r₁ _ r₂ _ heq
        dsimp only at heq
        have h1 : P ⟨r₁.val, by omega⟩ ∈ ({P ⟨r₂.val, by omega⟩, P ⟨r₂.val + 1, by omega⟩} : Finset (Fin 11)) := by
          rw [← heq]; simp
        have h2 : P ⟨r₁.val + 1, by omega⟩ ∈ ({P ⟨r₂.val, by omega⟩, P ⟨r₂.val + 1, by omega⟩} : Finset (Fin 11)) := by
          rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1 h2
        have hA : r₁.val = r₂.val ∨ r₁.val = r₂.val + 1 := by
          rcases h1 with h' | h'
          · left; exact congrArg (Fin.val (n := pLen + 1)) (P.injective h')
          · right; exact congrArg (Fin.val (n := pLen + 1)) (P.injective h')
        have hB : r₁.val + 1 = r₂.val ∨ r₁.val + 1 = r₂.val + 1 := by
          rcases h2 with h' | h'
          · left; exact congrArg (Fin.val (n := pLen + 1)) (P.injective h')
          · right; exact congrArg (Fin.val (n := pLen + 1)) (P.injective h')
        exact Fin.ext (by omega)
    have hsub_le : (F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) ⊂ linkEdges F v := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => by
        simp only [mem_image, mem_filter] at he
        obtain ⟨t, ⟨ht0, hvt⟩, rfl⟩ := he
        exact Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨hF₀_sub ht0, hvt⟩, rfl⟩, ?_⟩
      intro heq
      -- `v` belongs to a boundary edge `{v, a_next}` of `S₀`, whose unique adjacent facet `S' ≠ S₀` gives a face `t' ∉ F₀`!
      have hF_card := (link_two_regular hs hnc hc hball v).2.2.2
      -- Even simpler: `{v, a_next}` is in exact 2 faces of `F`, only 1 of which is in `F₀` (from `facetFan_incident_boundary`)!
      -- Actually we already know `cRot` has `d` distinct vertices, and `{v, a_next}` has an adjacent facet `S' ≠ S₀`
      -- containing a vertex `w ∉ S₀`, which is in `linkVerts F v`!
      -- Just use `boundary_edge_unique_adjacent_facet`? Even easier: `S₀` has `dot n₀ = h₀` and `0 ∈ hull p`,
      -- so `∃ w ∉ S₀`; and by `hullFaces_connected`, some edge of `F` crosses from `S₀` to `univ \ S₀`?
      -- Simplest: `{v, a_next}` has degree 2 in `F`, and `a_next = P 0` has degree 1 in `F₀.filter (v ∈ ·)`!
      have hdeg_F0 : (((F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v)).filter (fun e => a_next ∈ e)).card = 1 := by
        rw [hF₀_edges]
        have hfeq : (Finset.univ.image (fun r : Fin pLen =>
            ({P ⟨r.val, by omega⟩, P ⟨r.val + 1, by omega⟩} : Finset (Fin 11)))).filter (fun e => a_next ∈ e) =
            {({P ⟨0, by omega⟩, P ⟨1, by omega⟩} : Finset (Fin 11))} := by
          ext e; simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨r, rfl⟩, ha_in⟩
            simp only [mem_insert, mem_singleton, ha_next_eq] at ha_in
            rcases ha_in with h' | h'
            · have hr0 : r.val = 0 := (congrArg Fin.val (P.injective h')).symm
              simp only [hr0]
            · have := congrArg Fin.val (P.injective h'); dsimp at this; omega
          · rintro rfl
            exact ⟨⟨⟨0, by omega⟩, rfl⟩, by rw [ha_next_eq]; simp⟩
        rw [hfeq, Finset.card_singleton]
      have ha_lv : a_next ∈ linkVerts F v := by
        have he : ({P ⟨0, by omega⟩, P ⟨1, by omega⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
          rw [← heq, hF₀_edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin pLen))
        exact (link_two_regular hs hnc hc hball v).2.1 _ he |>.2.2 (by rw [ha_next_eq]; simp)
      have hdeg_F := (link_two_regular hs hnc hc hball v).1 a_next ha_lv
      rw [← heq] at hdeg_F
      omega
    have hcard_lt := Finset.card_lt_card hsub_le
    have hcard_le_d : (linkEdges F v).card ≤ d := by
      rw [hlink_eq]; calc _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := Finset.card_fin d
    omega
  have hcRot_eq_P : ∀ (r : ℕ) (hr : r ≤ pLen), cRot ⟨r, by omega⟩ = P ⟨r, by omega⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      rcases r with _ | r'
      · exact hcRot0
      · by_cases hr0 : r' = 0
        · subst hr0; exact hcRot1
        · have hprev := ih r' (by omega) (by omega)
          have hprev2 := ih (r' - 1) (by omega) (by omega)
          -- `{P r', P (r'+1)}` is in `linkEdges F v`, so `P (r'+1)` is adjacent to `cRot r'` in `cRot`!
          have he : ({P ⟨r', by omega⟩, P ⟨r' + 1, by omega⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
            have hmem : ({P ⟨r', by omega⟩, P ⟨r' + 1, by omega⟩} : Finset (Fin 11)) ∈
                (F₀.filter (fun t => v ∈ t)).image (fun t => t.erase v) := by
              rw [hF₀_edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r', by omega⟩ : Fin pLen))
            simp only [mem_image, mem_filter] at hmem
            obtain ⟨t, ⟨ht0, hvt⟩, hteq⟩ := hmem
            exact Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨hF₀_sub ht0, hvt⟩, hteq⟩
          rw [hlink_rot] at he
          simp only [mem_image, mem_univ, true_and] at he
          obtain ⟨k, hk⟩ := he
          have hr'_in : cRot ⟨r', by omega⟩ ∈ ({cRot k, cRot ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) := by
            rw [hk, hprev]; simp
          simp only [mem_insert, mem_singleton] at hr'_in
          rcases hr'_in with h1 | h2
          · have hk_eq : k = ⟨r', by omega⟩ := (cRot.injective h1).symm
            have hmod : (k.val + 1) % d = r' + 1 := by rw [hk_eq]; dsimp; exact Nat.mod_eq_of_lt (by omega)
            have hk1_eq : (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r' + 1, by omega⟩ := Fin.ext hmod
            have hk' : ({P ⟨r', by omega⟩, cRot ⟨r' + 1, by omega⟩} : Finset (Fin 11)) =
                {P ⟨r', by omega⟩, P ⟨r' + 1, by omega⟩} := by
              conv_lhs => rw [← hprev, ← hk_eq, ← hk1_eq]
              exact hk
            have hmem1 : cRot ⟨r' + 1, by omega⟩ ∈ ({P ⟨r', by omega⟩, P ⟨r' + 1, by omega⟩} : Finset (Fin 11)) := by
              rw [← hk']; simp
            simp only [mem_insert, mem_singleton] at hmem1
            rcases hmem1 with h' | h'
            · exfalso; have := cRot.injective (h'.trans hprev.symm); simp at this
            · exact h'
          · -- `r' = (k + 1) % d`, so `k = r' - 1`, giving `P (r' + 1) = cRot (r' - 1) = P (r' - 1)`, impossible!
            exfalso
            have hk_eq : k = ⟨r' - 1, by omega⟩ := by
              have hval := congrArg Fin.val (cRot.injective h2); dsimp at hval
              apply Fin.ext; dsimp
              by_cases hk1 : k.val + 1 < d
              · rw [Nat.mod_eq_of_lt hk1] at hval; omega
              · have hkd : k.val + 1 = d := by omega
                rw [hkd, Nat.mod_self] at hval; omega
            have hmem1 : cRot ⟨r' - 1, by omega⟩ ∈ ({P ⟨r', by omega⟩, P ⟨r' + 1, by omega⟩} : Finset (Fin 11)) := by
              rw [← hk, ← hk_eq]; simp
            rw [hprev2] at hmem1
            simp only [mem_insert, mem_singleton] at hmem1
            rcases hmem1 with h' | h'
            · have := congrArg Fin.val (P.injective h'); dsimp at this; omega
            · have := congrArg Fin.val (P.injective h'); dsimp at this; omega
  -- Now the complementary path has length `m = d - pLen ≥ 1`:
  -- `Q s := cRot ⟨(d - s) % d, _⟩` for `s = 0, ..., m`, with `Q 0 = a_next`, `Q m = a_prev`,
  -- and every intermediate `Q s` (`0 < s < m`) is `∉ S₀`!
  let m := d - pLen
  have hm1 : 1 ≤ m := by omega
  let Q : Fin (m + 1) → Fin 11 := fun s => cRot ⟨(d - s.val) % d, Nat.mod_lt _ (by omega)⟩
  have hQ0 : Q ⟨0, by omega⟩ = a_next := by
    simp only [Q, Nat.sub_zero, Nat.mod_self, hcRot0, ha_next_eq]
  have hQm : Q ⟨m, by omega⟩ = a_prev := by
    have hsub : d - m = pLen := by omega
    have hmod : (d - m) % d = pLen := by rw [hsub, Nat.mod_eq_of_lt hpLen_lt_d]
    simp only [Q, hmod, hcRot_eq_P pLen le_rfl, ha_prev_eq]
  have hQ_mid_not_S₀ : ∀ (s : ℕ) (hs0 : 0 < s) (hsm : s < m), Q ⟨s, by omega⟩ ∉ S₀ := by
    intro s hs0 hsm hS₀_mem
    have hQ_lv : Q ⟨s, by omega⟩ ∈ linkVerts F v := by
      have he : ({Q ⟨s, by omega⟩, cRot ⟨((d - s) % d + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
        rw [hlink_rot]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨(d - s) % d, Nat.mod_lt _ (by omega)⟩ : Fin d))
      exact (link_two_regular hs hnc hc hball v).2.1 _ he |>.2.2 (by simp)
    obtain ⟨idx, hidx⟩ := hS₀_cover _ hQ_lv hS₀_mem
    have heq := (hcRot_eq_P idx.val (by omega)).trans hidx
    have hfin := cRot.injective heq
    have hval := congrArg Fin.val hfin; dsimp [Q] at hval
    rw [Nat.mod_eq_of_lt (by omega : d - s < d)] at hval
    omega
  -- Reindex `(F \ F₀).filter (v ∈ ·)` as `Fin m` via `s ↦ {v, Q s, Q (s + 1)}`!
  have hbij_comp : (F \ F₀).filter (fun t => v ∈ t) =
      Finset.univ.image (fun s : Fin m => ({v, Q ⟨s.val, by omega⟩, Q ⟨s.val + 1, by omega⟩} : Finset (Fin 11))) := by
    -- First characterize `(F \ F₀).filter (v ∈ ·)` via `linkEdges F v \ F₀_edges`!
    have hQ_edge : ∀ s : Fin m, ({Q ⟨s.val, by omega⟩, Q ⟨s.val + 1, by omega⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
      intro s
      rw [hlink_rot]
      let idx : Fin d := ⟨d - (s.val + 1), by omega⟩
      refine Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, ?_⟩
      have h1 : (⟨(d - (s.val + 1)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = idx :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 : (⟨(idx.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
          ⟨(d - s.val) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
        dsimp [idx]; congr 1; omega)
      simp only [Q, h1, h2]
      exact Finset.pair_comm _ _
    ext t; simp only [mem_filter, mem_sdiff, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨htF, ht0⟩, hvt⟩
      have he : t.erase v ∈ linkEdges F v := Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨htF, hvt⟩, rfl⟩
      rw [hlink_rot] at he
      simp only [mem_image, mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := he
      -- `k.val ≥ pLen` (if `k.val < pLen`, then `t.erase v = {P k, P (k+1)}`, so `t ∈ F₀`, contradiction!).
      have hk_ge : pLen ≤ k.val := by
        by_contra hlt; push Not at hlt
        have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1_eq : (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k.val + 1, by omega⟩ := Fin.ext hmod
        rw [hk1_eq, hcRot_eq_P k.val (by omega), hcRot_eq_P (k.val + 1) (by omega)] at hk
        have hmem_F0 : t.erase v ∈ (F₀.filter (fun t' => v ∈ t')).image (fun t' => t'.erase v) := by
          rw [hF₀_edges, ← hk]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k.val, hlt⟩ : Fin pLen))
        simp only [mem_image, mem_filter] at hmem_F0
        obtain ⟨t', ⟨ht'0, hvt'⟩, hert'⟩ := hmem_F0
        have hteq : t' = t := by rw [← Finset.insert_erase hvt', ← Finset.insert_erase hvt, hert']
        exact ht0 (hteq ▸ ht'0)
      let s : Fin m := ⟨d - 1 - k.val, by omega⟩
      refine ⟨s, ?_⟩
      have h1 : (⟨(d - (s.val + 1)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = k :=
        Fin.ext (by dsimp [s]; rw [show d - (d - 1 - k.val + 1) = k.val by omega, Nat.mod_eq_of_lt k.isLt])
      have h2 : (⟨(d - s.val) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp [s]; congr 1; omega)
      have hteq : t = insert v (t.erase v) := (Finset.insert_erase hvt).symm
      rw [hteq, ← hk]; simp only [Q, h1, h2]
      ext x; simp [or_comm, or_left_comm]
    · rintro ⟨s, rfl⟩
      have he := hQ_edge s
      simp only [linkEdges, mem_image, mem_filter] at he
      obtain ⟨t, ⟨htF, hvt⟩, her⟩ := he
      have hteq : t = {v, Q ⟨s.val, by omega⟩, Q ⟨s.val + 1, by omega⟩} := by
        rw [← Finset.insert_erase hvt, her]
      rw [← hteq]
      refine ⟨⟨htF, fun ht0 => ?_⟩, hvt⟩
      -- If `t ∈ F₀`, then `t.erase v = {P r, P (r+1)}` for some `r < pLen`, impossible because
      -- `Q s` and `Q (s+1)` correspond to indices `d - 1 - s ≥ pLen` in `cRot`!
      have hmem_F0 : t.erase v ∈ (F₀.filter (fun t' => v ∈ t')).image (fun t' => t'.erase v) :=
        Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨ht0, hvt⟩, rfl⟩
      rw [hF₀_edges, her] at hmem_F0
      simp only [mem_image, mem_univ, true_and] at hmem_F0
      obtain ⟨r, hr⟩ := hmem_F0
      -- Both `{Q s, Q (s+1)}` and `{P r, P (r+1)}` are equal, so their `cRot`-indices `{d - 1 - s, (d - s) % d}`
      -- and `{r, r + 1}` are equal!
      have hQ1 : Q ⟨s.val + 1, by omega⟩ = cRot ⟨d - 1 - s.val, by omega⟩ := by
        simp only [Q, show d - (s.val + 1) = d - 1 - s.val by omega, Nat.mod_eq_of_lt (by omega : d - 1 - s.val < d)]
      have h1_in : cRot ⟨d - 1 - s.val, by omega⟩ ∈ ({cRot ⟨r.val, by omega⟩, cRot ⟨r.val + 1, by omega⟩} : Finset (Fin 11)) := by
        rw [hcRot_eq_P r.val (by omega), hcRot_eq_P (r.val + 1) (by omega), hr, ← hQ1]; simp
      have h0_in : Q ⟨s.val, by omega⟩ ∈ ({cRot ⟨r.val, by omega⟩, cRot ⟨r.val + 1, by omega⟩} : Finset (Fin 11)) := by
        rw [hcRot_eq_P r.val (by omega), hcRot_eq_P (r.val + 1) (by omega), hr]; simp
      simp only [mem_insert, mem_singleton] at h1_in h0_in
      have hA : d - 1 - s.val = r.val ∨ d - 1 - s.val = r.val + 1 := by
        rcases h1_in with h' | h'
        · left; exact congrArg Fin.val (cRot.injective h')
        · right; exact congrArg Fin.val (cRot.injective h')
      have hB : (d - s.val) % d = r.val ∨ (d - s.val) % d = r.val + 1 := by
        rcases h0_in with h' | h'
        · left; exact congrArg Fin.val (cRot.injective h')
        · right; exact congrArg Fin.val (cRot.injective h')
      by_cases hs0 : s.val = 0
      · rw [hs0, Nat.sub_zero, Nat.mod_self] at hB
        -- `r = 0` and `d - 1 = 0 ∨ d - 1 = 1`, impossible since `d ≥ 3`!
        omega
      · rw [Nat.mod_eq_of_lt (by omega : d - s.val < d)] at hB
        omega
  have hinj_comp : Set.InjOn (fun s : Fin m =>
      ({v, Q ⟨s.val, by omega⟩, Q ⟨s.val + 1, by omega⟩} : Finset (Fin 11))) ↑(Finset.univ : Finset (Fin m)) := by
    intro s₁ _ s₂ _ heq
    dsimp only at heq
    have her1 : ({v, Q ⟨s₁.val, by omega⟩, Q ⟨s₁.val + 1, by omega⟩} : Finset (Fin 11)).erase v =
        {Q ⟨s₁.val, by omega⟩, Q ⟨s₁.val + 1, by omega⟩} := by
      rw [Finset.erase_insert (by simp only [Q, mem_insert, mem_singleton, not_or]; exact ⟨(hcRot_ne _).symm, (hcRot_ne _).symm⟩)]
    have her2 : ({v, Q ⟨s₂.val, by omega⟩, Q ⟨s₂.val + 1, by omega⟩} : Finset (Fin 11)).erase v =
        {Q ⟨s₂.val, by omega⟩, Q ⟨s₂.val + 1, by omega⟩} := by
      rw [Finset.erase_insert (by simp only [Q, mem_insert, mem_singleton, not_or]; exact ⟨(hcRot_ne _).symm, (hcRot_ne _).symm⟩)]
    have hpair : ({Q ⟨s₁.val, by omega⟩, Q ⟨s₁.val + 1, by omega⟩} : Finset (Fin 11)) =
                 {Q ⟨s₂.val, by omega⟩, Q ⟨s₂.val + 1, by omega⟩} := by rw [← her1, ← her2, heq]
    have h1 : Q ⟨s₁.val + 1, by omega⟩ ∈ ({Q ⟨s₂.val, by omega⟩, Q ⟨s₂.val + 1, by omega⟩} : Finset (Fin 11)) := by
      rw [← hpair]; simp
    have h2 : Q ⟨s₁.val, by omega⟩ ∈ ({Q ⟨s₂.val, by omega⟩, Q ⟨s₂.val + 1, by omega⟩} : Finset (Fin 11)) := by
      rw [← hpair]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    have hA : d - (s₁.val + 1) = (d - s₂.val) % d ∨ d - (s₁.val + 1) = d - (s₂.val + 1) := by
      rcases h1 with h' | h'
      · left; have := congrArg Fin.val (cRot.injective h'); dsimp [Q] at this; rwa [Nat.mod_eq_of_lt (by omega)] at this
      · right; have := congrArg Fin.val (cRot.injective h'); dsimp [Q] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hB : (d - s₁.val) % d = (d - s₂.val) % d ∨ (d - s₁.val) % d = d - (s₂.val + 1) := by
      rcases h2 with h' | h'
      · left; exact congrArg Fin.val (cRot.injective h')
      · right; have := congrArg Fin.val (cRot.injective h'); dsimp [Q] at this
        have hs2lt := s₂.isLt
        rwa [Nat.mod_eq_of_lt (by omega : d - (s₂.val + 1) < d)] at this
    apply Fin.ext
    have hs1lt := s₁.isLt; have hs2lt := s₂.isLt
    by_cases hs1 : s₁.val = 0 <;> by_cases hs2 : s₂.val = 0
    · omega
    · rw [hs1, Nat.sub_zero, Nat.mod_self] at hB
      rw [Nat.mod_eq_of_lt (by omega : d - s₂.val < d)] at hA hB; omega
    · rw [hs2, Nat.sub_zero, Nat.mod_self] at hA hB
      rw [Nat.mod_eq_of_lt (by omega : d - s₁.val < d)] at hB; omega
    · rw [Nat.mod_eq_of_lt (by omega : d - s₁.val < d)] at hB
      rw [Nat.mod_eq_of_lt (by omega : d - s₂.val < d)] at hA hB; omega
  -- Show EVERY step `s : Fin m` has `0 < det2 (π₂ v) (π₂ (Q s)) (π₂ (Q (s + 1)))`!
  -- For `s = 0`: if `m = 1`, `Q 0 = a_next, Q 1 = a_prev`, so `0 < det2 (π₂ v) (π₂ a_next) (π₂ a_prev)`!
  -- If `m ≥ 2`, `Q 1 ∉ S₀`, so by `hmid_det`, `0 < det2 (π₂ v) (π₂ a_next) (π₂ (Q 1))`!
  -- And by `horient_adj`, the sign propagates from `s` to `s + 1` for ALL `s : Fin m`!
  have hstep_pos : ∀ s : Fin m, 0 < det2 (π₂ v) (π₂ (Q ⟨s.val, by omega⟩)) (π₂ (Q ⟨s.val + 1, by omega⟩)) := by
    have hstep_0 : 0 < det2 (π₂ v) (π₂ (Q ⟨0, by omega⟩)) (π₂ (Q ⟨1, by omega⟩)) := by
      rw [hQ0]
      by_cases hm_eq1 : m = 1
      · have : (⟨1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext hm_eq1.symm
        rw [this, hQm]; exact hdet_span
      · exact hmid_det (Q ⟨1, by omega⟩) (hQ_mid_not_S₀ 1 (by decide) (by omega))
    have hind : ∀ (r : ℕ) (hr : r < m),
        0 < det2 (π₂ v) (π₂ (Q ⟨r, by omega⟩)) (π₂ (Q ⟨r + 1, by omega⟩)) := by
      intro r
      induction r with
      | zero => intro _; exact hstep_0
      | succ r' ih =>
        intro hr
        have hprev := ih (by omega)
        have hf1 : ({v, Q ⟨r' + 1, by omega⟩, Q ⟨r', by omega⟩} : Finset (Fin 11)) ∈ F \ F₀ := by
          have hmem : ({v, Q ⟨r', by omega⟩, Q ⟨r' + 1, by omega⟩} : Finset (Fin 11)) ∈ (F \ F₀).filter (fun t => v ∈ t) := by
            rw [hbij_comp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r', by omega⟩ : Fin m))
          have h1 := (mem_filter.mp hmem).1
          have heq : ({v, Q ⟨r', by omega⟩, Q ⟨r' + 1, by omega⟩} : Finset (Fin 11)) =
                     {v, Q ⟨r' + 1, by omega⟩, Q ⟨r', by omega⟩} := by ext x; simp [or_comm]
          rwa [← heq]
        have hf2 : ({v, Q ⟨r' + 1, by omega⟩, Q ⟨r' + 2, by omega⟩} : Finset (Fin 11)) ∈ F \ F₀ := by
          have hmem : ({v, Q ⟨r' + 1, by omega⟩, Q ⟨r' + 2, by omega⟩} : Finset (Fin 11)) ∈ (F \ F₀).filter (fun t => v ∈ t) := by
            rw [hbij_comp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r' + 1, hr⟩ : Fin m))
          exact (mem_filter.mp hmem).1
        have hne_02 : Q ⟨r', by omega⟩ ≠ Q ⟨r' + 2, by omega⟩ := by
          apply cRot.injective.ne
          intro h'; have hval := congrArg Fin.val h'; dsimp at hval
          by_cases hr0 : r' = 0
          · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : d - 2 < d)] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega : d - r' < d), Nat.mod_eq_of_lt (by omega : d - (r' + 2) < d)] at hval; omega
        have hopp := horient_adj hf1 hf2 hne_02
        rw [det2_swap] at hopp
        nlinarith only [hopp, hprev]
    intro s; exact hind s.val s.isLt
  -- Apply `sector_path_angle_sum` to `Q`!
  rw [hbij_comp, Finset.sum_image hinj_comp]
  have hterm : ∀ s : Fin m,
      triAngle π₂ ({v, Q ⟨s.val, by omega⟩, Q ⟨s.val + 1, by omega⟩}) v =
      posAngle (sub2 (π₂ (Q ⟨s.val, by omega⟩)) (π₂ v)) (sub2 (π₂ (Q ⟨s.val + 1, by omega⟩)) (π₂ v)) := by
    intro s
    apply triAngle_eq_posAngle _ (hstep_pos s)
    rw [Finset.erase_insert (by simp only [Q, mem_insert, mem_singleton, not_or]; exact ⟨(hcRot_ne _).symm, (hcRot_ne _).symm⟩)]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hsum := sector_path_angle_sum hm1 (fun s => sub2 (π₂ (Q s)) (π₂ v))
    (by dsimp only; rw [hQ0, hQm]; simpa [det2, sub2] using hdet_span)
    (fun s => by simpa [det2, sub2] using hstep_pos s)
    (fun s hs0 hsm => by dsimp only; rw [hQ0]; simpa [det2, sub2] using hmid_det _ (hQ_mid_not_S₀ s hs0 hsm))
  dsimp only at hsum
  rw [hQ0, hQm] at hsum
  exact hsum

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_strict_int
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_boundary_fan_path
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_sum_boundary
