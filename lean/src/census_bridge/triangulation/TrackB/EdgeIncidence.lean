import census_bridge.triangulation.TrackB.FacetFan
import Mathlib.Tactic

/-!
# Track B, Step 3: Edge Incidence (Condition 2 of `SimplicialSphere`)

Proves that every edge `e ∈ edges (listToTriangulation (hullFaces p))` belongs to **exact 2** faces:
1. `nonadjacent_chord_unique_facet`: any non-adjacent chord `{a, b}` of a facet `S` cannot lie in
   any other facet `S' ≠ S` (via the convex-quadrilateral diagonal intersection on the circle of `S`).
2. `boundary_edge_unique_adjacent_facet`: every boundary edge `{a, b}` of a facet `S` lies in
   a **unique** other facet `S' ≠ S` (via `tilt_supporting_plane` for existence and normal-pencil
   uniqueness for uniqueness).
3. `hullFaces_edge_two_faces`: every edge in `edges (listToTriangulation (hullFaces p))` has
   `(incidentFaces (listToTriangulation (hullFaces p)) e).card = 2`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

/-! ### 1. Boundary edges vs. chords in a facet's cyclic order -/

/-- Two vertices `a, b` form a boundary edge of facet `S` if `{a, b}` is one of the consecutive
cyclic pairs of `facetCycle p S hF`: `{v₀, L[0]}`, `{L[i], L[i+1]}`, or `{L[m-1], v₀}`. -/
def IsFacetBoundaryEdge {p : Configuration 11} (S : Finset (Fin 11)) (hF : IsFacet p S)
    (e : Finset (Fin 11)) : Prop :=
  let v₀ := facetBase S hF
  let L := facetRest p S hF
  (∃ h0 : 0 < L.length, e = {v₀, L[0]}) ∨
  (∃ (i : ℕ) (hi : i + 1 < L.length), e = {L[i], L[i + 1]}) ∨
  (∃ hm : 0 < L.length, e = {L[L.length - 1], v₀})

/-- Helper: 2D intersection of diagonals of a convex quadrilateral `(u₁, w₁, u₂, w₂)` with
`det2 u₁ u₂ w₁ < 0 < det2 u₁ u₂ w₂` and `det2 w₁ w₂ u₂ < 0 < det2 w₁ w₂ u₁`. -/
lemma quad_diagonals_intersect {u₁ u₂ w₁ w₂ : ℝ × ℝ}
    (h1 : det2 u₁ u₂ w₁ < 0) (h2 : 0 < det2 u₁ u₂ w₂)
    (h3 : 0 < det2 w₁ w₂ u₁) (h4 : det2 w₁ w₂ u₂ < 0) :
    ∃ (lam mu : ℝ), 0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧
      (1 - lam) * u₁.1 + lam * u₂.1 = (1 - mu) * w₁.1 + mu * w₂.1 ∧
      (1 - lam) * u₁.2 + lam * u₂.2 = (1 - mu) * w₁.2 + mu * w₂.2 := by
  let d₁ := -det2 u₁ u₂ w₁
  let d₂ := det2 u₁ u₂ w₂
  let e₁ := det2 w₁ w₂ u₁
  let e₂ := -det2 w₁ w₂ u₂
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := h2
  have he₁ : 0 < e₁ := h3
  have he₂ : 0 < e₂ := by dsimp [e₂]; linarith
  have hd_pos : 0 < d₁ + d₂ := by linarith
  have he_pos : 0 < e₁ + e₂ := by linarith
  have harea : d₁ + d₂ = e₁ + e₂ := by
    simp only [d₁, d₂, e₁, e₂, det2]; ring
  let lam := e₁ / (e₁ + e₂)
  let mu := d₁ / (d₁ + d₂)
  refine ⟨lam, mu, div_pos he₁ he_pos, (div_lt_one he_pos).mpr (by linarith),
    div_pos hd₁ hd_pos, (div_lt_one hd_pos).mpr (by linarith), ?_, ?_⟩
  · dsimp [lam, mu]
    rw [harea]
    field_simp [he_pos.ne']
    simp only [d₁, e₁, e₂, det2]
    ring
  · dsimp [lam, mu]
    rw [harea]
    field_simp [he_pos.ne']
    simp only [d₁, e₁, e₂, det2]
    ring

lemma det2_rot2 (a b c : ℝ × ℝ) : det2 c a b = det2 a b c := by
  simp only [det2]; ring

/-- Helper: strict `det2` sign for points on a facet's circle. -/
lemma facet_det2_pos_base {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {i j : ℕ} (hi : i < (facetRest p S hF).length) (hj : j < (facetRest p S hF).length)
    (hij : i < j) :
    0 < det2
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetBase S hF)))
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetRest p S hF)[i]))
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetRest p S hF)[j])) := by
  set v₀ := facetBase S hF
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < h := hc.trans_le hge
  have hr_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  have hbase := facetCoord2_base hs hn_u hh_pos hlt hnv₀
  have hmi := (mem_facetRest hF).mp (List.getElem_mem hi)
  have hmj := (mem_facetRest hF).mp (List.getElem_mem hj)
  have hci := facetCoord2_circle hs hn_u hh_pos hlt hnv₀ ((hS _).mp hmi.1)
  have hcj := facetCoord2_circle hs hn_u hh_pos hlt hnv₀ ((hS _).mp hmj.1)
  have hnei : (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[i])).1 ≠ Real.sqrt (1 - h ^ 2) ∨
              (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[i])).2 ≠ 0 := by
    by_contra hc'; push Not at hc'
    apply hmi.2
    apply facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀ ((hS _).mp hmi.1) hnv₀
    rw [hbase]; exact Prod.ext hc'.1 hc'.2
  have hnej : (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[j])).1 ≠ Real.sqrt (1 - h ^ 2) ∨
              (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[j])).2 ≠ 0 := by
    by_contra hc'; push Not at hc'
    apply hmj.2
    apply facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀ ((hS _).mp hmj.1) hnv₀
    rw [hbase]; exact Prod.ext hc'.1 hc'.2
  have hrxi := (circle_stereo_coords hr_pos hci hnei).1
  have hrxj := (circle_stereo_coords hr_pos hcj hnej).1
  have hpw := facetRest_pairwise_gt hs hnc hc hball hF
  have hdec := List.pairwise_iff_getElem.mp hpw i j hi hj hij
  rw [hbase]
  exact (det2_from_base hrxi hrxj).symm ▸ mul_pos (mul_pos hrxi hrxj) (sub_pos.mpr hdec)

lemma facet_det2_pos_three {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {i j k : ℕ} (hi : i < (facetRest p S hF).length)
    (hj : j < (facetRest p S hF).length)
    (hk : k < (facetRest p S hF).length)
    (hij : i < j) (hjk : j < k) :
    0 < det2
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetRest p S hF)[i]))
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetRest p S hF)[j]))
      (facetCoord2 (facetE1 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (facetE2 p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF))
                   (p (facetRest p S hF)[k])) := by
  set v₀ := facetBase S hF
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < h := hc.trans_le hge
  have hr_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  have hbase := facetCoord2_base hs hn_u hh_pos hlt hnv₀
  have hstereo : ∀ (idx : ℕ) (hidx : idx < (facetRest p S hF).length),
      facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[idx]) =
      (Real.sqrt (1 - h ^ 2) * (facetStereo p n h v₀ (facetRest p S hF)[idx] ^ 2 - 1) /
        (facetStereo p n h v₀ (facetRest p S hF)[idx] ^ 2 + 1),
       2 * Real.sqrt (1 - h ^ 2) * facetStereo p n h v₀ (facetRest p S hF)[idx] /
        (facetStereo p n h v₀ (facetRest p S hF)[idx] ^ 2 + 1)) := by
    intro idx hidx
    have hm := (mem_facetRest hF).mp (List.getElem_mem hidx)
    have hci := facetCoord2_circle hs hn_u hh_pos hlt hnv₀ ((hS _).mp hm.1)
    have hnei : (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[idx])).1 ≠ Real.sqrt (1 - h ^ 2) ∨
                (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p (facetRest p S hF)[idx])).2 ≠ 0 := by
      by_contra hc'; push Not at hc'
      apply hm.2
      apply facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀ ((hS _).mp hm.1) hnv₀
      rw [hbase]; exact Prod.ext hc'.1 hc'.2
    have hsc := circle_stereo_coords hr_pos hci hnei
    exact Prod.ext hsc.2.1 hsc.2.2
  rw [hstereo i hi, hstereo j hj, hstereo k hk, det2_three_stereo]
  have hpw := facetRest_pairwise_gt hs hnc hc hball hF
  have h1 : 0 < facetStereo p n h v₀ (facetRest p S hF)[i] -
                facetStereo p n h v₀ (facetRest p S hF)[j] :=
    sub_pos.mpr (List.pairwise_iff_getElem.mp hpw i j hi hj hij)
  have h2 : 0 < facetStereo p n h v₀ (facetRest p S hF)[j] -
                facetStereo p n h v₀ (facetRest p S hF)[k] :=
    sub_pos.mpr (List.pairwise_iff_getElem.mp hpw j k hj hk hjk)
  have h3 : 0 < facetStereo p n h v₀ (facetRest p S hF)[i] -
                facetStereo p n h v₀ (facetRest p S hF)[k] :=
    sub_pos.mpr (List.pairwise_iff_getElem.mp hpw i k hi hk (hij.trans hjk))
  positivity

/-- If `{a, b} ⊆ S` (`a ≠ b`) is NOT a boundary edge of `S`, then any facet `S'` containing `{a, b}`
must equal `S`. -/
theorem nonadjacent_chord_unique_facet {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S S' : Finset (Fin 11)} (hF : IsFacet p S) (hF' : IsFacet p S')
    {a b : Fin 11} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S)
    (haS' : a ∈ S') (hbS' : b ∈ S')
    (hnotbd : ¬ IsFacetBoundaryEdge S hF {a, b}) :
    S' = S := by
  set v₀ := facetBase S hF
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  set L := facetRest p S hF
  have hL_len : L.length = S.card - 1 := facetRest_length hF
  have hm : 2 ≤ L.length := by have := hF.1; omega
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < h := hc.trans_le hge
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn_u hh_pos hlt hnv₀
  set e₁ := facetE1 p n h v₀
  set e₂ := facetE2 p n h v₀
  have hpos_base : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
      0 < det2 (facetCoord2 e₁ e₂ (p v₀)) (facetCoord2 e₁ e₂ (p L[i])) (facetCoord2 e₁ e₂ (p L[j])) :=
    fun hi hj hij => facet_det2_pos_base hs hnc hc hball hF hi hj hij
  have hpos_three : ∀ {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
      i < j → j < k →
      0 < det2 (facetCoord2 e₁ e₂ (p L[i])) (facetCoord2 e₁ e₂ (p L[j])) (facetCoord2 e₁ e₂ (p L[k])) :=
    fun hi hj hk hij hjk => facet_det2_pos_three hs hnc hc hball hF hi hj hk hij hjk
  have hsep : ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ a ∧ w₁ ≠ b ∧
      det2 (facetCoord2 e₁ e₂ (p a)) (facetCoord2 e₁ e₂ (p b)) (facetCoord2 e₁ e₂ (p w₁)) < 0 ∧
      0 < det2 (facetCoord2 e₁ e₂ (p a)) (facetCoord2 e₁ e₂ (p b)) (facetCoord2 e₁ e₂ (p w₂)) ∧
      0 < det2 (facetCoord2 e₁ e₂ (p w₁)) (facetCoord2 e₁ e₂ (p w₂)) (facetCoord2 e₁ e₂ (p a)) ∧
      det2 (facetCoord2 e₁ e₂ (p w₁)) (facetCoord2 e₁ e₂ (p w₂)) (facetCoord2 e₁ e₂ (p b)) < 0 := by
    have hnd : L.Nodup := facetRest_nodup hF
    have h0_lt : 0 < L.length := by omega
    have hml_lt : L.length - 1 < L.length := by omega
    by_cases hav : a = v₀
    · subst hav
      have hbL : b ∈ L := (mem_facetRest hF).mpr ⟨hbS, hab.symm⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; apply hnotbd; left; exact ⟨h0_lt, rfl⟩
      have hjm : j ≠ L.length - 1 := by
        intro hm'; subst hm'; apply hnotbd; right; right
        exact ⟨h0_lt, Finset.pair_comm _ _⟩
      have h0j : 0 < j := by omega
      have hjm' : j < L.length - 1 := by omega
      refine ⟨L[0], ((mem_facetRest hF).mp (List.getElem_mem h0_lt)).1,
              L[L.length - 1], ((mem_facetRest hF).mp (List.getElem_mem hml_lt)).1,
              ((mem_facetRest hF).mp (List.getElem_mem h0_lt)).2, ?_, ?_, ?_, ?_, ?_⟩
      · intro heq
        have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨j, hj⟩) heq
        simp at this; omega
      · rw [det2_swap]; linarith [hpos_base h0_lt hj h0j]
      · exact hpos_base hj hml_lt hjm'
      · rw [det2_cycle]; exact hpos_base h0_lt hml_lt (by omega)
      · rw [det2_swap]; linarith [hpos_three h0_lt hj hml_lt h0j hjm']
    · by_cases hbv : b = v₀
      · subst hbv
        have haL : a ∈ L := (mem_facetRest hF).mpr ⟨haS, hav⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL
        have hi0 : i ≠ 0 := by
          intro h0; subst h0; apply hnotbd; left; exact ⟨h0_lt, Finset.pair_comm _ _⟩
        have him : i ≠ L.length - 1 := by
          intro hm'; subst hm'; apply hnotbd; right; right; exact ⟨h0_lt, rfl⟩
        have h0i : 0 < i := by omega
        have him' : i < L.length - 1 := by omega
        refine ⟨L[L.length - 1], ((mem_facetRest hF).mp (List.getElem_mem hml_lt)).1,
                L[0], ((mem_facetRest hF).mp (List.getElem_mem h0_lt)).1, ?_,
                ((mem_facetRest hF).mp (List.getElem_mem hml_lt)).2, ?_, ?_, ?_, ?_⟩
        · intro heq
          have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨L.length - 1, hml_lt⟩) (a₂ := ⟨i, hi⟩) heq
          simp at this; omega
        · rw [det2_rot2, det2_swap]; linarith [hpos_base hi hml_lt him']
        · rw [det2_rot2]; exact hpos_base h0_lt hi h0i
        · rw [det2_rot2]; exact hpos_three h0_lt hi hml_lt h0i him'
        · rw [det2_swap, det2_rot2]; linarith [hpos_base h0_lt hml_lt (by omega)]
      · have haL : a ∈ L := (mem_facetRest hF).mpr ⟨haS, hav⟩
        have hbL : b ∈ L := (mem_facetRest hF).mpr ⟨hbS, hbv⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL
        have hij_ne : i ≠ j := fun heq => hab (by subst heq; rfl)
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · have hgap : i + 1 < j := by
            by_contra hle'
            have heq : j = i + 1 := by omega
            subst heq
            apply hnotbd; right; left; exact ⟨i, hj, rfl⟩
          have hi1 : i + 1 < L.length := by omega
          refine ⟨L[i + 1], ((mem_facetRest hF).mp (List.getElem_mem hi1)).1,
                  v₀, hv₀S, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro heq
            have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, hi1⟩) (a₂ := ⟨i, hi⟩) heq
            simp at this
          · intro heq
            have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, hi1⟩) (a₂ := ⟨j, hj⟩) heq
            simp at this; omega
          · rw [det2_swap]; linarith [hpos_three hi hi1 hj (by omega) hgap]
          · rw [det2_cycle]; exact hpos_base hi hj hij
          · rw [det2_rot2]; exact hpos_base hi hi1 (by omega)
          · rw [det2_swap, det2_cycle]; linarith [hpos_base hi1 hj hgap]
        · have hgap : j + 1 < i := by
            by_contra hle'
            have heq : i = j + 1 := by omega
            subst heq
            apply hnotbd; right; left; exact ⟨j, hi, Finset.pair_comm _ _⟩
          have hj1 : j + 1 < L.length := by omega
          refine ⟨v₀, hv₀S,
                  L[j + 1], ((mem_facetRest hF).mp (List.getElem_mem hj1)).1,
                  Ne.symm hav, Ne.symm hbv, ?_, ?_, ?_, ?_⟩
          · rw [det2_cycle, det2_swap]; linarith [hpos_base hj hi hji]
          · rw [det2_rot2]; exact hpos_three hj hj1 hi (by omega) hgap
          · exact hpos_base hj1 hi hgap
          · rw [det2_swap]; linarith [hpos_base hj hj1 (by omega)]
  obtain ⟨w₁, hw₁S, w₂, hw₂S, hw₁a, hw₁b, h1, h2, h3, h4⟩ := hsep
  obtain ⟨lam, mu, hlam0, hlam1, hmu0, hmu1, hx_eq, hy_eq⟩ := quad_diagonals_intersect h1 h2 h3 h4
  let lhs3 : Dir := fun k => (1 - lam) * p a k + lam * p b k
  let rhs3 : Dir := fun k => (1 - mu) * p w₁ k + mu * p w₂ k
  have h3d : lhs3 = rhs3 := by
    have hdot_l : ∀ d : Dir, dot d lhs3 = (1 - lam) * dot d (p a) + lam * dot d (p b) := by
      intro d; simp only [dot, lhs3, Fin.sum_univ_three]; ring
    have hdot_r : ∀ d : Dir, dot d rhs3 = (1 - mu) * dot d (p w₁) + mu * dot d (p w₂) := by
      intro d; simp only [dot, rhs3, Fin.sum_univ_three]; ring
    have he1 : dot e₁ lhs3 = dot e₁ rhs3 := by rw [hdot_l, hdot_r]; exact hx_eq
    have he2 : dot e₂ lhs3 = dot e₂ rhs3 := by rw [hdot_l, hdot_r]; exact hy_eq
    have hn3 : dot n lhs3 = dot n rhs3 := by
      rw [hdot_l, hdot_r, (hS a).mp haS, (hS b).mp hbS, (hS w₁).mp hw₁S, (hS w₂).mp hw₂S]; ring
    have hxl := onb_expand h11 h22 hn_u h12 h1n h2n lhs3
    have hxr := onb_expand h11 h22 hn_u h12 h1n h2n rhs3
    rw [he1, he2, hn3] at hxl
    exact hxl.trans hxr.symm
  obtain ⟨hn', hle', hS'⟩ := facetNormal_spec hF'
  set n' := facetNormal p S' hF'
  set h' := facetHeight p S' hF'
  have hdl : dot n' lhs3 = h' := by
    have : dot n' lhs3 = (1 - lam) * dot n' (p a) + lam * dot n' (p b) := by
      simp only [dot, lhs3, Fin.sum_univ_three]; ring
    rw [this, (hS' a).mp haS', (hS' b).mp hbS']; ring
  have hdr : dot n' rhs3 = (1 - mu) * dot n' (p w₁) + mu * dot n' (p w₂) := by
    simp only [dot, rhs3, Fin.sum_univ_three]; ring
  rw [h3d, hdr] at hdl
  have hw₁_eq : dot n' (p w₁) = h' := by
    have hnn1 : 0 ≤ (1 - mu) * (h' - dot n' (p w₁)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (hle' w₁))
    have hnn2 : 0 ≤ mu * (h' - dot n' (p w₂)) :=
      mul_nonneg hmu0.le (sub_nonneg.mpr (hle' w₂))
    have hsum0 : (1 - mu) * (h' - dot n' (p w₁)) + mu * (h' - dot n' (p w₂)) = 0 := by linarith
    have hz : (1 - mu) * (h' - dot n' (p w₁)) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | h0 <;> linarith
  have hw₁S' : w₁ ∈ S' := (hS' w₁).mpr hw₁_eq
  have hcard3 : (faceToFinset (a, b, w₁)).card = 3 := by
    simp only [faceToFinset]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hw₁b.symm]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hab, hw₁a.symm⟩
  have hsubS' : faceToFinset (a, b, w₁) ⊆ S' := by
    intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsubS : faceToFinset (a, b, w₁) ⊆ S := by
    intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact facet_eq_of_face_subset hs hnc hc hball hF' hF hcard3 hsubS' hsubS

/-! ### 2. Outward edge normal and unique adjacent facet for a boundary edge -/

/-- For any boundary edge `{a, b}` (`a ≠ b`) of a facet `S`, there exists a unit vector `u`
orthogonal to `n = facetNormal p S hF` with `dot u (p a) = dot u (p b)` and
`∀ j ∈ S, j ≠ a → j ≠ b → dot u (p j) < dot u (p a)`. -/
lemma boundary_edge_outward_normal {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {a b : Fin 11} (hab : a ≠ b) (hbd : IsFacetBoundaryEdge S hF {a, b}) :
    ∃ u : Dir, dot u u = 1 ∧ dot (facetNormal p S hF) u = 0 ∧
      dot u (p a) = dot u (p b) ∧
      (∀ j ∈ S, j ≠ a → j ≠ b → dot u (p j) < dot u (p a)) := by
  dsimp only [IsFacetBoundaryEdge] at hbd
  set v₀ := facetBase S hF
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  set L := facetRest p S hF
  have hL_def : (facetRest p S hF).length = L.length := rfl
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < h := hc.trans_le hge
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn_u hh_pos hlt hnv₀
  set e₁ := facetE1 p n h v₀
  set e₂ := facetE2 p n h v₀
  have hpos_base : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
      0 < det2 (facetCoord2 e₁ e₂ (p v₀)) (facetCoord2 e₁ e₂ (p L[i])) (facetCoord2 e₁ e₂ (p L[j])) :=
    fun hi hj hij => facet_det2_pos_base hs hnc hc hball hF hi hj hij
  have hpos_three : ∀ {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
      i < j → j < k →
      0 < det2 (facetCoord2 e₁ e₂ (p L[i])) (facetCoord2 e₁ e₂ (p L[j])) (facetCoord2 e₁ e₂ (p L[k])) :=
    fun hi hj hk hij hjk => facet_det2_pos_three hs hnc hc hball hF hi hj hk hij hjk
  have horient : ∃ x y : Fin 11, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ({x, y} : Finset (Fin 11)) = {a, b} ∧
      ∀ j ∈ S, j ≠ x → j ≠ y →
        0 < det2 (facetCoord2 e₁ e₂ (p x)) (facetCoord2 e₁ e₂ (p y)) (facetCoord2 e₁ e₂ (p j)) := by
    have hnd : L.Nodup := facetRest_nodup hF
    rcases hbd with ⟨h0, heq⟩ | ⟨i, hi, heq⟩ | ⟨hm, heq⟩
    · have h0m := (mem_facetRest hF).mp (List.getElem_mem h0)
      refine ⟨v₀, L[0], hv₀S, h0m.1, h0m.2.symm, heq.symm, ?_⟩
      intro j hjS hjv hj0
      have hjL : j ∈ L := (mem_facetRest hF).mpr ⟨hjS, hjv⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hjL
      have hk0 : 0 < k := by
        by_contra hle'; have : k = 0 := by omega
        subst this; exact hj0 rfl
      exact hpos_base h0 hk hk0
    · have hi' : i < L.length := by omega
      have him := (mem_facetRest hF).mp (List.getElem_mem hi')
      have hi1m := (mem_facetRest hF).mp (List.getElem_mem hi)
      have hne_i : L[i] ≠ L[i + 1] := by
        intro h'; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨i + 1, hi⟩) h'
        simp at this
      refine ⟨L[i], L[i + 1], him.1, hi1m.1, hne_i, heq.symm, ?_⟩
      intro j hjS hji hji1
      by_cases hjv : j = v₀
      · subst hjv
        rw [det2_cycle]
        exact hpos_base hi' hi (by omega)
      · have hjL : j ∈ L := (mem_facetRest hF).mpr ⟨hjS, hjv⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hjL
        have hki : k ≠ i := fun h' => hji (by subst h'; rfl)
        have hki1 : k ≠ i + 1 := fun h' => hji1 (by subst h'; rfl)
        rcases lt_or_gt_of_ne hki with hlt' | hgt'
        · rw [det2_cycle]
          exact hpos_three hk hi' hi hlt' (by omega)
        · exact hpos_three hi' hi hk (by omega) (by omega)
    · have hml_lt : L.length - 1 < L.length := by omega
      have hml := (mem_facetRest hF).mp (List.getElem_mem hml_lt)
      refine ⟨L[L.length - 1], v₀, hml.1, hv₀S, hml.2, heq.symm, ?_⟩
      intro j hjS hjl hjv
      have hjL : j ∈ L := (mem_facetRest hF).mpr ⟨hjS, hjv⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hjL
      have hkl : k < L.length - 1 := by
        by_contra hge'; have : k = L.length - 1 := by omega
        subst this; exact hjl rfl
      rw [det2_rot2]
      exact hpos_base hk hml_lt hkl
  obtain ⟨x, y, hxS, hyS, hxy, hpair_eq, hdet_pos⟩ := horient
  let qx := facetCoord2 e₁ e₂ (p x)
  let qy := facetCoord2 e₁ e₂ (p y)
  let dx := qy.1 - qx.1
  let dy := qy.2 - qx.2
  have hnorm2 : 0 < dx ^ 2 + dy ^ 2 := by
    have hne_q : qx ≠ qy := fun heq => hxy (facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀
      ((hS x).mp hxS) ((hS y).mp hyS) heq)
    have hne_d : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0; push Not at h0
      apply hne_q; exact Prod.ext (by linarith) (by linarith)
    rcases hne_d with h0 | h0
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg dy]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg dx]
  let s := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm2
  let w := add3 (smul3 dy e₁) (smul3 (-dx) e₂)
  let u := smul3 s⁻¹ w
  have huu : dot u u = 1 := by
    have hww : dot w w = dx ^ 2 + dy ^ 2 := by
      simp only [w, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, h11, h22, h12,
        dot_comm e₂ e₁]; ring
    simp only [u, dot_smul_left, dot_smul_right, hww]
    have hsq : s ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt hnorm2.le
    field_simp [hs_pos.ne']; linarith
  have hnu : dot n u = 0 := by
    have h1n' : dot e₁ n = 0 := h1n
    have h2n' : dot e₂ n = 0 := h2n
    simp only [u, w, dot_smul_right, dot_add_right, dot_comm n e₁, dot_comm n e₂, h1n', h2n']; ring
  have hdot_u : ∀ z : Dir, dot u z - dot u (p x) =
      -s⁻¹ * det2 qx qy (facetCoord2 e₁ e₂ z) := by
    intro z
    simp only [u, w, dot_smul_left, dot_add_left, det2, facetCoord2, qx, qy, dx, dy]
    ring
  have huxy : dot u (p y) = dot u (p x) := by
    have h0 := hdot_u (p y)
    have hd0 : det2 qx qy qy = 0 := by simp only [det2]; ring
    change dot u (p y) - dot u (p x) = -s⁻¹ * det2 qx qy qy at h0
    rw [hd0, mul_zero] at h0
    linarith
  have hpair_cases : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    have ha_in : a ∈ ({x, y} : Finset (Fin 11)) := by rw [hpair_eq]; simp
    have hb_in : b ∈ ({x, y} : Finset (Fin 11)) := by rw [hpair_eq]; simp
    simp only [mem_insert, mem_singleton] at ha_in hb_in
    rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
    · exact (hab rfl).elim
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  refine ⟨u, huu, hnu, ?_, ?_⟩
  · rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huxy.symm
    · exact huxy
  · intro j hjS hja hjb
    have hjx : j ≠ x := by rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hjy : j ≠ y := by rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hpos := hdet_pos j hjS hjx hjy
    have hdu := hdot_u (p j)
    have hua : dot u (p x) = dot u (p a) := by
      rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact huxy.symm
    rw [hua] at hdu
    have hneg : -s⁻¹ * det2 qx qy (facetCoord2 e₁ e₂ (p j)) < 0 := by
      have : 0 < s⁻¹ * det2 qx qy (facetCoord2 e₁ e₂ (p j)) := mul_pos (inv_pos.mpr hs_pos) hpos
      linarith
    linarith

/-- Every boundary edge `{a, b}` of a facet `S` belongs to a **unique** other facet `S' ≠ S`. -/
theorem boundary_edge_unique_adjacent_facet {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {a b : Fin 11} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S)
    (hbd : IsFacetBoundaryEdge S hF {a, b}) :
    ∃! S' : Finset (Fin 11), IsFacet p S' ∧ S' ≠ S ∧ a ∈ S' ∧ b ∈ S' := by
  set n := facetNormal p S hF
  set h := facetHeight p S hF
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨u, huu, hnu, huab, hult⟩ := boundary_edge_outward_normal hs hnc hc hball hF hab hbd
  have hcompl : (Finset.univ \ S).Nonempty := by
    have hh0 : c ≤ h := support_height_pos_of_ball hc hball hn_u hle
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hall : ∀ i : Fin 11, dot n (p i) = h := fun i => (hS i).mp (hemp (Finset.mem_univ i))
    have h0mem : (0 : E3) ∈ hull p := hball (Metric.mem_closedBall_self hc.le)
    let f : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 n : E3)).toLinearMap
    have hsub : hull p ⊆ {x : E3 | f x = h} := by
      have hconv : Convex ℝ {x : E3 | f x = h} := by
        intro x hx y hy a0 b0 _ _ hab0
        change f (a0 • x + b0 • y) = h
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]
        linear_combination h * hab0
      apply convexHull_min _ hconv
      rintro _ ⟨i, rfl⟩
      change ⟪(toLp 2 n : E3), (toLp 2 (p i) : E3)⟫ = h
      rw [inner_toLp_eq_dot]; exact hall i
    have hf0 : f 0 = h := hsub h0mem
    rw [map_zero] at hf0
    linarith
  have huS : ∀ i ∈ S, dot u (p i) ≤ dot u (p a) := by
    intro i hi
    by_cases hia : i = a
    · rw [hia]
    · by_cases hib : i = b
      · rw [hib, huab]
      · exact (hult i hi hia hib).le
  obtain ⟨α, n', _, hn', hle', hkeep, _, jstar, hjstar, hjstar_eq⟩ :=
    tilt_supporting_plane hn_u huu hnu hle hS haS huS hcompl
  let S₀ := Finset.univ.filter (fun i : Fin 11 => dot n' (p i) = dot n' (p a))
  have haS₀ : a ∈ S₀ := mem_filter.mpr ⟨mem_univ a, rfl⟩
  have hbS₀ : b ∈ S₀ := mem_filter.mpr ⟨mem_univ b, hkeep b hbS huab.symm⟩
  have hjS₀ : jstar ∈ S₀ := mem_filter.mpr ⟨mem_univ jstar, hjstar_eq⟩
  have hjNotS : jstar ∉ S := (mem_sdiff.mp hjstar).2
  have hS₀_card : 3 ≤ S₀.card := by
    have hsub : ({a, b, jstar} : Finset (Fin 11)) ⊆ S₀ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hja : jstar ≠ a := fun h' => hjNotS (h' ▸ haS)
    have hjb : jstar ≠ b := fun h' => hjNotS (h' ▸ hbS)
    have hc3 : ({a, b, jstar} : Finset (Fin 11)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjb.symm]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hab, hja.symm⟩
    exact hc3 ▸ Finset.card_le_card hsub
  have hF₀ : IsFacet p S₀ := ⟨hS₀_card, n', dot n' (p a), hn', hle', fun i => by simp [S₀]⟩
  have hS₀_ne : S₀ ≠ S := fun heq => hjNotS (heq ▸ hjS₀)
  refine ⟨S₀, ⟨hF₀, hS₀_ne, haS₀, hbS₀⟩, ?_⟩
  rintro S₁ ⟨hF₁, hS₁_ne, haS₁, hbS₁⟩
  let d := sub3 (p b) (p a)
  have hd_ne : d ≠ 0 := by
    intro hz; apply hnc a b hab; funext k
    have hk := congrFun hz k; simp only [d, sub3, Pi.zero_apply] at hk; linarith
  have hdd : 0 < dot d d := (dot_self_pos_iff d).mpr hd_ne
  let sd := Real.sqrt (dot d d)
  have hsd : 0 < sd := Real.sqrt_pos.mpr hdd
  let e3 := smul3 sd⁻¹ d
  have he33 : dot e3 e3 = 1 := by
    simp only [e3, dot_smul_left, dot_smul_right]
    have hsq : sd ^ 2 = dot d d := Real.sq_sqrt hdd.le
    field_simp [hsd.ne']; linarith
  have hna : dot n (p a) = h := (hS a).mp haS
  have hnb : dot n (p b) = h := (hS b).mp hbS
  have hnd : dot n d = 0 := by simp only [d, dot_sub_right, hnb, hna, sub_self]
  have hud : dot u d = 0 := by simp only [d, dot_sub_right, huab, sub_self]
  have hne3 : dot n e3 = 0 := by simp only [e3, dot_smul_right, hnd, mul_zero]
  have hue3 : dot u e3 = 0 := by simp only [e3, dot_smul_right, hud, mul_zero]
  have hw_ex : ∃ w ∈ S, w ≠ a ∧ w ≠ b := by
    have hsub : ({a, b} : Finset (Fin 11)) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < (S \ {a, b}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]
      have := hF.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwm := mem_sdiff.mp hw
    exact ⟨w, hwm.1, fun h' => hwm.2 (by simp [h']), fun h' => hwm.2 (by simp [h'])⟩
  obtain ⟨w, hwS, hwa, hwb⟩ := hw_ex
  have hnw : dot n (p w) = h := (hS w).mp hwS
  have huw_lt : dot u (p w) < dot u (p a) := hult w hwS hwa hwb
  set n₁ := facetNormal p S₁ hF₁
  set h₁ := facetHeight p S₁ hF₁
  obtain ⟨hn₁, hle₁, hS₁⟩ := facetNormal_spec hF₁
  have hdecomp : ∀ (m : Dir) (hm_h : ℝ),
      dot m (p a) = hm_h → dot m (p b) = hm_h → dot m (p w) < hm_h →
      m = add3 (smul3 (dot n m) n) (smul3 (dot u m) u) ∧ 0 < dot u m := by
    intro m hm_h hma hmb hmw
    have hme3 : dot e3 m = 0 := by
      simp only [e3, d, dot_smul_left, dot_sub_left, dot_comm (p b) m, dot_comm (p a) m,
        hma, hmb, sub_self, mul_zero]
    have hexp := onb_expand hn_u huu he33 hnu hne3 hue3 m
    rw [hme3] at hexp
    have hmeq : m = add3 (smul3 (dot n m) n) (smul3 (dot u m) u) := by
      funext k; have hk := congrFun hexp k
      simp only [add3, smul3] at hk ⊢; linarith
    have hmw_dot : dot m (p w) - dot m (p a) = dot u m * (dot u (p w) - dot u (p a)) := by
      conv_lhs => rw [hmeq]
      simp only [dot_add_left, dot_smul_left, hnw, hna]
      ring
    have hbeta : 0 < dot u m := by nlinarith
    exact ⟨hmeq, hbeta⟩
  have hw_not_S₁ : w ∉ S₁ := by
    intro hwS₁
    apply hS₁_ne
    have hc3 : (faceToFinset (a, b, w)).card = 3 := by
      simp only [faceToFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwb.symm]
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hwa.symm⟩
    exact facet_eq_of_face_subset hs hnc hc hball hF₁ hF hc3
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have hmw₁ : dot n₁ (p w) < h₁ := lt_of_le_of_ne (hle₁ w) (fun h' => hw_not_S₁ ((hS₁ w).mpr h'))
  have hn₁a : dot n₁ (p a) = h₁ := (hS₁ a).mp haS₁
  have hn₁b : dot n₁ (p b) = h₁ := (hS₁ b).mp hbS₁
  obtain ⟨hn₁_eq, hβ₁⟩ := hdecomp n₁ h₁ hn₁a hn₁b hmw₁
  have hw_not_S₀ : w ∉ S₀ := by
    intro hwS₀
    apply hS₀_ne
    have hc3 : (faceToFinset (a, b, w)).card = 3 := by
      simp only [faceToFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwb.symm]
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hwa.symm⟩
    exact facet_eq_of_face_subset hs hnc hc hball hF₀ hF hc3
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have hmw₀ : dot n' (p w) < dot n' (p a) :=
    lt_of_le_of_ne (hle' w) (fun h' => hw_not_S₀ (mem_filter.mpr ⟨mem_univ w, h'⟩))
  obtain ⟨hn'_eq, hβ₀⟩ := hdecomp n' (dot n' (p a)) rfl (hkeep b hbS huab.symm) hmw₀
  have hj₁_ex : ∃ j₁ ∈ S₁, j₁ ∉ S := by
    have hsub : ({a, b} : Finset (Fin 11)) ⊆ S₁ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < (S₁ \ {a, b}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]
      have := hF₁.1; omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp hpos
    have hm₁ := mem_sdiff.mp hj₁
    have hj₁S₁ : j₁ ∈ S₁ := hm₁.1
    refine ⟨j₁, hj₁S₁, fun hj₁S => hS₁_ne ?_⟩
    have hj₁a : j₁ ≠ a := fun h' => hm₁.2 (by simp [h'])
    have hj₁b : j₁ ≠ b := fun h' => hm₁.2 (by simp [h'])
    have hc3 : (faceToFinset (a, b, j₁)).card = 3 := by
      simp only [faceToFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hj₁b.symm]
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hj₁a.symm⟩
    exact facet_eq_of_face_subset hs hnc hc hball hF₁ hF hc3
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  obtain ⟨j₁, hj₁S₁, hj₁NotS⟩ := hj₁_ex
  have hdiff_eval : ∀ (m : Dir), m = add3 (smul3 (dot n m) n) (smul3 (dot u m) u) → ∀ i : Fin 11,
      dot m (p i) - dot m (p a) = dot n m * (dot n (p i) - h) + dot u m * (dot u (p i) - dot u (p a)) := by
    intro m hm_eq i
    conv_lhs => rw [hm_eq]
    simp only [dot_add_left, dot_smul_left, hna]
    ring
  have hden_star : 0 < h - dot n (p jstar) :=
    sub_pos.mpr (lt_of_le_of_ne (hle jstar) (fun h' => hjNotS ((hS jstar).mpr h')))
  have hden_j1 : 0 < h - dot n (p j₁) :=
    sub_pos.mpr (lt_of_le_of_ne (hle j₁) (fun h' => hj₁NotS ((hS j₁).mpr h')))
  have hratio_le1 : dot n n' / dot u n' ≤ dot n n₁ / dot u n₁ := by
    have h0 := hdiff_eval n' hn'_eq jstar
    rw [hjstar_eq, sub_self] at h0
    have h1 := hdiff_eval n₁ hn₁_eq jstar
    have h1_le : dot n₁ (p jstar) - dot n₁ (p a) ≤ 0 := by rw [hn₁a]; linarith [hle₁ jstar]
    rw [div_le_div_iff₀ hβ₀ hβ₁]
    nlinarith
  have hratio_le2 : dot n n₁ / dot u n₁ ≤ dot n n' / dot u n' := by
    have h1 := hdiff_eval n₁ hn₁_eq j₁
    rw [(hS₁ j₁).mp hj₁S₁, hn₁a, sub_self] at h1
    have h0 := hdiff_eval n' hn'_eq j₁
    have h0_le : dot n' (p j₁) - dot n' (p a) ≤ 0 := by linarith [hle' j₁]
    rw [div_le_div_iff₀ hβ₁ hβ₀]
    nlinarith
  have hratio_eq : dot n n₁ / dot u n₁ = dot n n' / dot u n' := le_antisymm hratio_le2 hratio_le1
  have hnorm₁ : (dot n n₁) ^ 2 + (dot u n₁) ^ 2 = 1 := by
    have h1 := onb_dot hn_u huu he33 hnu hne3 hue3 n₁ n₁
    have hme3 : dot e3 n₁ = 0 := by
      simp only [e3, d, dot_smul_left, dot_sub_left, dot_comm (p b) n₁, dot_comm (p a) n₁,
        hn₁a, hn₁b, sub_self, mul_zero]
    rw [hn₁, hme3] at h1
    linear_combination -h1
  have hnorm₀ : (dot n n') ^ 2 + (dot u n') ^ 2 = 1 := by
    have h0 := onb_dot hn_u huu he33 hnu hne3 hue3 n' n'
    have hme3 : dot e3 n' = 0 := by
      simp only [e3, d, dot_smul_left, dot_sub_left, dot_comm (p b) n', dot_comm (p a) n',
        hkeep b hbS huab.symm, sub_self, mul_zero]
    rw [hn', hme3] at h0
    linear_combination -h0
  have hβ_eq : dot u n₁ = dot u n' := by
    set a1 := dot n n₁
    set b1 := dot u n₁
    set a0 := dot n n'
    set b0 := dot u n'
    have hcross : a1 * b0 = a0 * b1 := (div_eq_div_iff hβ₁.ne' hβ₀.ne').mp hratio_eq
    have hsq_eq : b1 ^ 2 = b0 ^ 2 := by
      have hmul : (a1 ^ 2 + b1 ^ 2) * b0 ^ 2 = (a0 ^ 2 + b0 ^ 2) * b1 ^ 2 := by
        linear_combination (a1 * b0 + a0 * b1) * hcross
      change a1 ^ 2 + b1 ^ 2 = 1 at hnorm₁
      change a0 ^ 2 + b0 ^ 2 = 1 at hnorm₀
      rw [hnorm₁, hnorm₀] at hmul
      linarith
    nlinarith only [hsq_eq, hβ₁, hβ₀]
  have hα_eq : dot n n₁ = dot n n' := by
    rw [hβ_eq] at hratio_eq
    exact (div_left_inj' hβ₀.ne').mp hratio_eq
  have hn₁_eq_n' : n₁ = n' := by
    rw [hn₁_eq, hn'_eq, hα_eq, hβ_eq]
  have hh₁_eq : h₁ = dot n' (p a) := by
    rw [← hn₁a, hn₁_eq_n']
  ext x
  rw [hS₁]
  change dot n₁ (p x) = h₁ ↔ x ∈ S₀
  rw [hn₁_eq_n', hh₁_eq]
  simp [S₀]

/-! ### 3. Counting incident fan faces within a single facet -/

/-- Exact count of faces in `facetFan p S hF` containing a boundary edge `e` of `S`. -/
lemma facetFan_incident_boundary {p : Configuration 11}
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {e : Finset (Fin 11)} (hbd : IsFacetBoundaryEdge S hF e) :
    (((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => e ⊆ t)).card = 1 := by
  dsimp only [IsFacetBoundaryEdge] at hbd
  set v₀ := facetBase S hF
  set L := facetRest p S hF
  have hL_def : (facetRest p S hF).length = L.length := rfl
  have hnd : L.Nodup := facetRest_nodup hF
  have hmem_L : ∀ x ∈ L, x ≠ v₀ := fun x hx => ((mem_facetRest hF).mp hx).2
  have hm : 2 ≤ L.length := by rw [facetRest_length hF]; have := hF.1; omega
  have hfan_mem : ∀ f, f ∈ facetFan p S hF ↔ ∃ (k : ℕ) (hk : k + 1 < L.length), f = (v₀, L[k], L[k + 1]) :=
    fun _ => mem_fanFromBase_iff
  rcases hbd with ⟨h0, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨hm0, rfl⟩
  · have hsub_eq : ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({v₀, L[0]} : Finset (Fin 11)) ⊆ t) =
        {faceToFinset (v₀, L[0], L[1])} := by
      ext t
      simp only [mem_filter, List.mem_toFinset, List.mem_map, mem_singleton]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
        obtain ⟨k, hk, rfl⟩ := (hfan_mem f).mp hf
        have h0_in : L[0] ∈ faceToFinset (v₀, L[k], L[k + 1]) := hsub (by simp)
        simp only [faceToFinset, mem_insert, mem_singleton] at h0_in
        rcases h0_in with h1 | h2 | h3
        · exact (hmem_L L[0] (List.getElem_mem h0) h1).elim
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, h0⟩) (a₂ := ⟨k, by omega⟩) h2
          simp at this; subst this; rfl
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, h0⟩) (a₂ := ⟨k + 1, hk⟩) h3
          simp at this
      · rintro rfl
        refine ⟨⟨(v₀, L[0], L[1]), (hfan_mem _).mpr ⟨0, by omega, rfl⟩, rfl⟩, ?_⟩
        intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> tauto
    rw [hsub_eq, Finset.card_singleton]
  · have hi' : i < L.length := by omega
    have hsub_eq : ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({L[i], L[i + 1]} : Finset (Fin 11)) ⊆ t) =
        {faceToFinset (v₀, L[i], L[i + 1])} := by
      ext t
      simp only [mem_filter, List.mem_toFinset, List.mem_map, mem_singleton]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
        obtain ⟨k, hk, rfl⟩ := (hfan_mem f).mp hf
        have hi_in : L[i] ∈ faceToFinset (v₀, L[k], L[k + 1]) := hsub (by simp)
        have hi1_in : L[i + 1] ∈ faceToFinset (v₀, L[k], L[k + 1]) := hsub (by simp)
        simp only [faceToFinset, mem_insert, mem_singleton] at hi_in hi1_in
        have hik : i = k ∨ i = k + 1 := by
          rcases hi_in with h1 | h2 | h3
          · exact (hmem_L L[i] (List.getElem_mem hi') h1).elim
          · left; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨k, by omega⟩) h2; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi'⟩) (a₂ := ⟨k + 1, hk⟩) h3; simpa using this
        have hi1k : i + 1 = k ∨ i + 1 = k + 1 := by
          rcases hi1_in with h1 | h2 | h3
          · exact (hmem_L L[i + 1] (List.getElem_mem hi) h1).elim
          · left; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨k, by omega⟩) h2; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨k + 1, hk⟩) h3; simpa using this
        have hk_eq : k = i := by omega
        subst hk_eq; rfl
      · rintro rfl
        refine ⟨⟨(v₀, L[i], L[i + 1]), (hfan_mem _).mpr ⟨i, hi, rfl⟩, rfl⟩, ?_⟩
        intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> tauto
    rw [hsub_eq, Finset.card_singleton]
  · have hml_lt : L.length - 1 < L.length := by omega
    have hml2_lt : L.length - 2 < L.length := by omega
    have hsub_eq : ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({L[L.length - 1], v₀} : Finset (Fin 11)) ⊆ t) =
        {faceToFinset (v₀, L[L.length - 2], L[L.length - 1])} := by
      ext t
      simp only [mem_filter, List.mem_toFinset, List.mem_map, mem_singleton]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
        obtain ⟨k, hk, rfl⟩ := (hfan_mem f).mp hf
        have hm_in : L[L.length - 1] ∈ faceToFinset (v₀, L[k], L[k + 1]) := hsub (by simp)
        simp only [faceToFinset, mem_insert, mem_singleton] at hm_in
        rcases hm_in with h1 | h2 | h3
        · exact (hmem_L L[L.length - 1] (List.getElem_mem hml_lt) h1).elim
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨L.length - 1, hml_lt⟩) (a₂ := ⟨k, by omega⟩) h2
          simp at this; omega
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨L.length - 1, hml_lt⟩) (a₂ := ⟨k + 1, hk⟩) h3
          simp at this
          have hk_eq : k = L.length - 2 := by omega
          subst hk_eq
          have heq1 : L.length - 2 + 1 = L.length - 1 := by omega
          simp only [heq1]
      · rintro rfl
        refine ⟨⟨(v₀, L[L.length - 2], L[L.length - 1]),
          (hfan_mem _).mpr ⟨L.length - 2, by omega, by
            have heq1 : L.length - 2 + 1 = L.length - 1 := by omega
            simp only [heq1]⟩, rfl⟩, ?_⟩
        intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> tauto
    rw [hsub_eq, Finset.card_singleton]

/-- An internal fan diagonal `{v₀, L[i]}` (`1 ≤ i`, `i + 1 < L.length`) belongs to exact 2 faces
of `facetFan p S hF`. -/
lemma facetFan_incident_diagonal {p : Configuration 11}
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < (facetRest p S hF).length) :
    (((facetFan p S hF).map faceToFinset).toFinset.filter
      (fun t => ({facetBase S hF, (facetRest p S hF)[i]} : Finset (Fin 11)) ⊆ t)).card = 2 := by
  set v₀ := facetBase S hF
  set L := facetRest p S hF
  have hnd : L.Nodup := facetRest_nodup hF
  have hmem_L : ∀ x ∈ L, x ≠ v₀ := fun x hx => ((mem_facetRest hF).mp hx).2
  have hi_lt : i < L.length := by omega
  have him1_lt : i - 1 < L.length := by omega
  have hfan_mem : ∀ f, f ∈ facetFan p S hF ↔ ∃ (k : ℕ) (hk : k + 1 < L.length), f = (v₀, L[k], L[k + 1]) :=
    fun _ => mem_fanFromBase_iff
  have hsub_eq : ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({v₀, L[i]} : Finset (Fin 11)) ⊆ t) =
      {faceToFinset (v₀, L[i - 1], L[i]), faceToFinset (v₀, L[i], L[i + 1])} := by
    ext t
    simp only [mem_filter, List.mem_toFinset, List.mem_map, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
      obtain ⟨k, hk, rfl⟩ := (hfan_mem f).mp hf
      have hi_in : L[i] ∈ faceToFinset (v₀, L[k], L[k + 1]) := hsub (by simp)
      simp only [faceToFinset, mem_insert, mem_singleton] at hi_in
      rcases hi_in with h1 | h2 | h3
      · exact (hmem_L L[i] (List.getElem_mem hi_lt) h1).elim
      · right
        have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨k, by omega⟩) h2
        simp at this; subst this; rfl
      · left
        have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨k + 1, hk⟩) h3
        simp at this
        have hk_eq : k = i - 1 := by omega
        subst hk_eq
        have heq1 : i - 1 + 1 = i := by omega
        simp only [heq1]
    · rintro (rfl | rfl)
      · refine ⟨⟨(v₀, L[i - 1], L[i]),
          (hfan_mem _).mpr ⟨i - 1, by omega, by
            have heq1 : i - 1 + 1 = i := by omega
            simp only [heq1]⟩, rfl⟩, ?_⟩
        intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> tauto
      · refine ⟨⟨(v₀, L[i], L[i + 1]), (hfan_mem _).mpr ⟨i, hi2, rfl⟩, rfl⟩, ?_⟩
        intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> tauto
  rw [hsub_eq, Finset.card_pair]
  intro heq
  have h1_in : L[i - 1] ∈ faceToFinset (v₀, L[i], L[i + 1]) := by
    rw [← heq]; simp [faceToFinset]
  simp only [faceToFinset, mem_insert, mem_singleton] at h1_in
  rcases h1_in with h1 | h2 | h3
  · exact hmem_L L[i - 1] (List.getElem_mem him1_lt) h1
  · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i - 1, him1_lt⟩) (a₂ := ⟨i, hi_lt⟩) h2
    simp at this; omega
  · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i - 1, him1_lt⟩) (a₂ := ⟨i + 1, hi2⟩) h3
    simp at this

/-! ### 4. Main Theorem: Condition 2 (`edge_two_faces`) -/

/-- Helper: every edge `e` of a fan triangle `(v₀, L[i], L[i+1])` is either a boundary edge of `S`
or an internal fan diagonal `{v₀, L[k]}` (`1 ≤ k`, `k + 1 < L.length`). -/
lemma fan_edge_cases {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S)
    {f : Face} (hf : f ∈ facetFan p S hF) {e : Finset (Fin 11)}
    (hsub : e ⊆ faceToFinset f) (hcard : e.card = 2) :
    IsFacetBoundaryEdge S hF e ∨
    ∃ (k : ℕ) (_hk1 : 1 ≤ k) (hk2 : k + 1 < (facetRest p S hF).length),
      e = {facetBase S hF, (facetRest p S hF)[k]} := by
  dsimp only [IsFacetBoundaryEdge]
  set v₀ := facetBase S hF
  set L := facetRest p S hF
  have hL_def : (facetRest p S hF).length = L.length := rfl
  have hfan_mem : f ∈ facetFan p S hF ↔ ∃ (i : ℕ) (hi : i + 1 < L.length), f = (v₀, L[i], L[i + 1]) :=
    mem_fanFromBase_iff
  obtain ⟨i, hi, rfl⟩ := hfan_mem.mp hf
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ ({v₀, L[i], L[i + 1]} : Finset (Fin 11)) := hsub (by simp)
  have hb : b ∈ ({v₀, L[i], L[i + 1]} : Finset (Fin 11)) := hsub (by simp)
  simp only [mem_insert, mem_singleton] at ha hb
  have h3 : ({a, b} : Finset (Fin 11)) = {v₀, L[i]} ∨
            ({a, b} : Finset (Fin 11)) = {v₀, L[i + 1]} ∨
            ({a, b} : Finset (Fin 11)) = {L[i], L[i + 1]} := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · left; rw [ha, hb]
    · right; left; rw [ha, hb]
    · left; rw [ha, hb, Finset.pair_comm]
    · exact (hab (ha.trans hb.symm)).elim
    · right; right; rw [ha, hb]
    · right; left; rw [ha, hb, Finset.pair_comm]
    · right; right; rw [ha, hb, Finset.pair_comm]
    · exact (hab (ha.trans hb.symm)).elim
  rcases h3 with heq | heq | heq
  · rw [heq]
    by_cases hi0 : i = 0
    · subst hi0; left; left; exact ⟨by omega, rfl⟩
    · right; exact ⟨i, by omega, hi, rfl⟩
  · rw [heq]
    by_cases him : i + 1 = L.length - 1
    · left; right; right
      refine ⟨by omega, ?_⟩
      change ({v₀, L[i + 1]} : Finset (Fin 11)) = {L[L.length - 1], v₀}
      rw [Finset.pair_comm]
      congr 1
      simp only [him]
    · right; exact ⟨i + 1, by omega, by omega, rfl⟩
  · left; right; left; exact ⟨i, hi, heq⟩

/-- Condition 2 of `SimplicialSphere`: every edge of `listToTriangulation (hullFaces p)` belongs
to exact 2 faces. -/
theorem hullFaces_edge_two_faces {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    ∀ e ∈ edges (listToTriangulation (hullFaces p)),
      (incidentFaces (listToTriangulation (hullFaces p)) e).card = 2 := by
  intro e he
  obtain ⟨t₀, ht₀, hesub, hecard⟩ := mem_edges_iff.mp he
  simp only [listToTriangulation, List.mem_toFinset, List.mem_map] at ht₀
  obtain ⟨f₀, hf₀, rfl⟩ := ht₀
  obtain ⟨S, hF, hf₀S⟩ := (mem_hullFaces_iff p f₀).mp hf₀
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
  have haS : a ∈ S := (facetFan_face_card_three hF hf₀S).2 (hesub (by simp))
  have hbS : b ∈ S := (facetFan_face_card_three hF hf₀S).2 (hesub (by simp))
  have hinc_mem : ∀ t, t ∈ incidentFaces (listToTriangulation (hullFaces p)) {a, b} ↔
      ∃ (S' : Finset (Fin 11)) (hF' : IsFacet p S'),
        a ∈ S' ∧ b ∈ S' ∧
        t ∈ ((facetFan p S' hF').map faceToFinset).toFinset.filter (fun t' => ({a, b} : Finset (Fin 11)) ⊆ t') := by
    intro t
    simp only [incidentFaces, listToTriangulation, mem_filter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hsub⟩
      obtain ⟨S', hF', hfS'⟩ := (mem_hullFaces_iff p f).mp hf
      have hsubS' := (facetFan_face_card_three hF' hfS').2
      exact ⟨S', hF', hsubS' (hsub (by simp)), hsubS' (hsub (by simp)), ⟨f, hfS', rfl⟩, hsub⟩
    · rintro ⟨S', hF', _, _, ⟨f, hfS', rfl⟩, hsub⟩
      exact ⟨⟨f, (mem_hullFaces_iff p f).mpr ⟨S', hF', hfS'⟩, rfl⟩, hsub⟩
  rcases fan_edge_cases hF hf₀S hesub (Finset.card_pair hab) with hbd | ⟨k, hk1, hk2, hpair_eq⟩
  · -- Case 1: `{a, b}` is a boundary edge of `S`.
    obtain ⟨S', ⟨hF', hS'_ne, haS', hbS'⟩, hS'_uniq⟩ :=
      boundary_edge_unique_adjacent_facet hs hnc hc hball hF hab haS hbS hbd
    have hbd' : IsFacetBoundaryEdge S' hF' {a, b} := by
      by_contra hnotbd'
      have := nonadjacent_chord_unique_facet hs hnc hc hball hF' hF hab haS' hbS' haS hbS hnotbd'
      exact hS'_ne this.symm
    let A := ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({a, b} : Finset (Fin 11)) ⊆ t)
    let B := ((facetFan p S' hF').map faceToFinset).toFinset.filter (fun t => ({a, b} : Finset (Fin 11)) ⊆ t)
    have hunion : incidentFaces (listToTriangulation (hullFaces p)) {a, b} = A ∪ B := by
      ext t
      rw [hinc_mem, mem_union]
      constructor
      · rintro ⟨S₁, hF₁, haS₁, hbS₁, ht₁⟩
        by_cases h1 : S₁ = S
        · subst h1; left; exact ht₁
        · have h2 : S₁ = S' := hS'_uniq S₁ ⟨hF₁, h1, haS₁, hbS₁⟩
          subst h2; right; exact ht₁
      · rintro (ht | ht)
        · exact ⟨S, hF, haS, hbS, ht⟩
        · exact ⟨S', hF', haS', hbS', ht⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t htA htB
      simp only [A, B, mem_filter, List.mem_toFinset, List.mem_map] at htA htB
      obtain ⟨⟨f₁, hf₁, rfl⟩, _⟩ := htA
      obtain ⟨⟨f₂, hf₂, heq⟩, _⟩ := htB
      obtain ⟨hc₁, hsub₁⟩ := facetFan_face_card_three hF hf₁
      obtain ⟨_, hsub₂⟩ := facetFan_face_card_three hF' hf₂
      rw [heq] at hsub₂
      exact hS'_ne (facet_eq_of_face_subset hs hnc hc hball hF hF' hc₁ hsub₁ hsub₂).symm
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      facetFan_incident_boundary hF hbd, facetFan_incident_boundary hF' hbd']
  · -- Case 2: `{a, b} = {v₀, L[k]}` is an internal fan diagonal of `S`.
    have hnotbd : ¬ IsFacetBoundaryEdge S hF {a, b} := by
      rw [hpair_eq]
      dsimp only [IsFacetBoundaryEdge]
      have hnd := facetRest_nodup hF
      have hmem_L : ∀ x ∈ facetRest p S hF, x ≠ facetBase S hF := fun x hx => ((mem_facetRest hF).mp hx).2
      have hk_lt : k < (facetRest p S hF).length := by omega
      rintro (⟨h0, heq⟩ | ⟨i, hi, heq⟩ | ⟨hm0, heq⟩)
      · have h0_in : (facetRest p S hF)[0] ∈ ({facetBase S hF, (facetRest p S hF)[k]} : Finset (Fin 11)) := by
          rw [heq]; simp
        simp only [mem_insert, mem_singleton] at h0_in
        rcases h0_in with h1 | h2
        · exact hmem_L _ (List.getElem_mem h0) h1
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, h0⟩) (a₂ := ⟨k, hk_lt⟩) h2
          simp at this; omega
      · have hv_in : facetBase S hF ∈ ({(facetRest p S hF)[i], (facetRest p S hF)[i + 1]} : Finset (Fin 11)) := by
          rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hv_in
        rcases hv_in with h1 | h2
        · exact hmem_L _ (List.getElem_mem (by omega)) h1.symm
        · exact hmem_L _ (List.getElem_mem hi) h2.symm
      · have hml_lt : (facetRest p S hF).length - 1 < (facetRest p S hF).length := by omega
        have hm_in : (facetRest p S hF)[(facetRest p S hF).length - 1] ∈
            ({facetBase S hF, (facetRest p S hF)[k]} : Finset (Fin 11)) := by
          rw [heq]; simp
        simp only [mem_insert, mem_singleton] at hm_in
        rcases hm_in with h1 | h2
        · exact hmem_L _ (List.getElem_mem hml_lt) h1
        · have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨(facetRest p S hF).length - 1, hml_lt⟩) (a₂ := ⟨k, hk_lt⟩) h2
          simp at this; omega
    have hEq : incidentFaces (listToTriangulation (hullFaces p)) {a, b} =
        ((facetFan p S hF).map faceToFinset).toFinset.filter (fun t => ({a, b} : Finset (Fin 11)) ⊆ t) := by
      ext t
      rw [hinc_mem]
      constructor
      · rintro ⟨S', hF', haS', hbS', ht'⟩
        have hSeq := nonadjacent_chord_unique_facet hs hnc hc hball hF hF' hab haS hbS haS' hbS' hnotbd
        subst hSeq; exact ht'
      · intro ht; exact ⟨S, hF, haS, hbS, ht⟩
    rw [hEq, hpair_eq]
    exact facetFan_incident_diagonal hF hk1 hk2

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.nonadjacent_chord_unique_facet
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.boundary_edge_unique_adjacent_facet
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_edge_two_faces
