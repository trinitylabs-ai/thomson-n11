import census_bridge.triangulation.TrackB.SchlegelCore

/-!
# Track B, Step 5b (Interior Vertices): Angle Sum `2π` at Every Vertex `v ∉ S₀`
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

set_option maxHeartbeats 1200000 in
/-- At every interior vertex `v ∉ sd.S₀`, the sum of Schlegel triangle angles in `F \ F₀` equals `2π`. -/
theorem schlegel_sum_interior {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) :
    ∀ v : Fin 11, v ∉ sd.S₀ →
      ∑ t ∈ (listToTriangulation (hullFaces p) \ sd.F₀).filter (fun t => v ∈ t),
        triAngle sd.π₂ t v = 2 * Real.pi := by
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
  intro v hv_not_S₀
  -- Every face in `F` containing `v` is in `F \ F₀`!
  have hfilt_eq : (F \ F₀).filter (fun t => v ∈ t) = F.filter (fun t => v ∈ t) := by
    ext t; simp only [mem_filter, mem_sdiff]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨htF, hvt⟩
      refine ⟨⟨htF, fun ht0 => hv_not_S₀ ?_⟩, hvt⟩
      simp only [F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map] at ht0
      obtain ⟨f, hf, rfl⟩ := ht0
      exact (facetFan_face_card_three hF₀ hf).2 hvt
  rw [hfilt_eq]
  obtain ⟨d, hd, cEmb, hcEmb_ne, hlink_eq⟩ := hullFaces_link_single_cycle hs hnc hc hball v
  -- Every adjacent pair `{cEmb i, cEmb ((i+1)%d)}` gives a face `{v, cEmb i, cEmb ((i+1)%d)} ∈ F \ F₀`.
  have hface_of_i : ∀ i : Fin d,
      ({v, cEmb i, cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) ∈ F \ F₀ := by
    intro i
    have he_mem : ({cEmb i, cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) ∈
        linkEdges F v := by
      rw [hlink_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [linkEdges, mem_image, mem_filter] at he_mem
    obtain ⟨t, ⟨htF, hvt⟩, her⟩ := he_mem
    have hteq : t = {v, cEmb i, cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
      rw [← Finset.insert_erase hvt, her]
    rw [← hteq]
    have hmem : t ∈ (F \ F₀).filter (fun t => v ∈ t) := by
      rw [hfilt_eq]; exact mem_filter.mpr ⟨htF, hvt⟩
    exact (mem_filter.mp hmem).1
  -- All `det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb ((i+1)%d)))` have the SAME nonzero sign!
  have hdet_nz : ∀ i : Fin d,
      det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) ≠ 0 := by
    intro i
    have hfi := (mem_sdiff.mp (hface_of_i i)).1
    have hne_idx : i ≠ ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this
      by_cases hlast : i.val + 1 = d
      · rw [hlast, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    exact hdet_ne_zero _ hfi v (cEmb i) (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) rfl
      (hcEmb_ne i).symm (hcEmb_ne _).symm (cEmb.injective.ne hne_idx)
  have hsame_step : ∀ i : Fin d,
      0 < det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) *
          det2 (π₂ v) (π₂ (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩))
                      (π₂ (cEmb ⟨((i.val + 1) % d + 1) % d, Nat.mod_lt _ (by omega)⟩)) := by
    intro i
    let j : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let k : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hki : cEmb i ≠ cEmb k := by
      apply cEmb.injective.ne
      intro heq; have hval := congrArg Fin.val heq
      dsimp [k, j] at hval
      have hmod2 : ((i.val + 1) % d + 1) % d = (i.val + 2) % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod2] at hval
      by_cases h1 : i.val + 2 < d
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · have h2 : (i.val + 2) % d = i.val + 2 - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hval; omega
    have hf1 : ({v, cEmb j, cEmb i} : Finset (Fin 11)) ∈ F \ F₀ := by
      have h := hface_of_i i
      have heq : ({v, cEmb i, cEmb j} : Finset (Fin 11)) = {v, cEmb j, cEmb i} := by
        ext x; simp [or_comm, or_left_comm]
      rwa [← heq]
    have hf2 : ({v, cEmb j, cEmb k} : Finset (Fin 11)) ∈ F \ F₀ := hface_of_i j
    have hopp := horient_adj hf1 hf2 hki
    have hsw : det2 (π₂ v) (π₂ (cEmb j)) (π₂ (cEmb i)) = -det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb j)) :=
      det2_swap _ _ _
    rw [hsw] at hopp
    linarith
  -- Therefore, either ALL `i` have `det2 > 0`, or ALL `i` have `det2 < 0`!
  have hall_same : (∀ i : Fin d, 0 < det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩))) ∨
                   (∀ i : Fin d, det2 (π₂ v) (π₂ (cEmb i)) (π₂ (cEmb ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) < 0) := by
    have hind : ∀ (r : ℕ) (hr : r < d),
        0 < det2 (π₂ v) (π₂ (cEmb ⟨0, by omega⟩)) (π₂ (cEmb ⟨1 % d, Nat.mod_lt _ (by omega)⟩)) *
            det2 (π₂ v) (π₂ (cEmb ⟨r, hr⟩)) (π₂ (cEmb ⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩)) := by
      intro r
      induction r with
      | zero => intro _; exact mul_self_pos.mpr (hdet_nz ⟨0, by omega⟩)
      | succ r' ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hsame_step ⟨r', by omega⟩
        have hmod : (r' + 1) % d = r' + 1 := Nat.mod_eq_of_lt hr
        have hfin : (⟨(r' + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r' + 1, hr⟩ := Fin.ext hmod
        rw [hfin] at h1 h2
        simp only [hmod] at h2
        set A := det2 (π₂ v) (π₂ (cEmb ⟨0, by omega⟩)) (π₂ (cEmb ⟨1 % d, Nat.mod_lt _ (by omega)⟩))
        set B := det2 (π₂ v) (π₂ (cEmb ⟨r', by omega⟩)) (π₂ (cEmb ⟨r' + 1, hr⟩))
        set C := det2 (π₂ v) (π₂ (cEmb ⟨r' + 1, hr⟩)) (π₂ (cEmb ⟨((r' + 1) + 1) % d, Nat.mod_lt _ (by omega)⟩))
        have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero (by
          have := hdet_nz ⟨r', by omega⟩; rwa [hfin] at this)
        have hprod : 0 < (A * B) * (B * C) := mul_pos h1 h2
        have hrearr : (A * B) * (B * C) = B ^ 2 * (A * C) := by ring
        rw [hrearr] at hprod
        nlinarith only [hprod, hB2]
    rcases lt_or_gt_of_ne (hdet_nz ⟨0, by omega⟩) with h0 | h0
    · right; intro i; have := hind i.val i.isLt; nlinarith only [this, h0]
    · left; intro i; have := hind i.val i.isLt; nlinarith only [this, h0]
  -- Orient the cycle `cOrd : Fin d ↪ Fin 11` so `0 < det2 (π₂ v) (π₂ (cOrd i)) (π₂ (cOrd ((i+1)%d)))` for ALL `i`!
  have hex_ord : ∃ cOrd : Fin d ↪ Fin 11,
      (∀ i : Fin d, cOrd i ≠ v) ∧
      linkEdges F v = Finset.univ.image (fun i : Fin d =>
        ({cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11))) ∧
      (∀ i : Fin d, 0 < det2 (π₂ v) (π₂ (cOrd i)) (π₂ (cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩))) := by
    rcases hall_same with hpos | hneg
    · exact ⟨cEmb, hcEmb_ne, hlink_eq, hpos⟩
    · -- Reverse `cEmb`: `cOrd i = cEmb (d - 1 - i)`!
      let rev : Fin d ↪ Fin d :=
        ⟨fun i => ⟨d - 1 - i.val, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      refine ⟨rev.trans cEmb, fun i => hcEmb_ne (rev i), ?_, ?_⟩
      · rw [hlink_eq]
        ext e; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hi := i.isLt
          refine ⟨⟨(d - 1 - (i.val + 1) % d), by omega⟩, ?_⟩
          have hnext : ((d - 1 - (i.val + 1) % d) + 1) % d = d - 1 - i.val := by
            by_cases h1 : i.val + 1 = d
            · rw [h1, Nat.mod_self]; simp; rw [show d - 1 + 1 = d by omega, Nat.mod_self]; omega
            · have h1lt : i.val + 1 < d := by omega
              rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]; omega
          have h1 : rev ⟨d - 1 - (i.val + 1) % d, by omega⟩ = ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp [rev]; have := Nat.mod_lt (i.val + 1) (by omega : 0 < d); omega)
          have h2 : rev ⟨((d - 1 - (i.val + 1) % d) + 1) % d, Nat.mod_lt _ (by omega)⟩ = i :=
            Fin.ext (by dsimp [rev]; rw [hnext]; omega)
          simp only [Function.Embedding.trans_apply, h1, h2, Finset.pair_comm]
        · rintro ⟨i, rfl⟩
          have hi := i.isLt
          refine ⟨rev ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩, ?_⟩
          have hnext : ((d - 1 - (i.val + 1) % d) + 1) % d = d - 1 - i.val := by
            by_cases h1 : i.val + 1 = d
            · rw [h1, Nat.mod_self]; simp; rw [show d - 1 + 1 = d by omega, Nat.mod_self]; omega
            · have h1lt : i.val + 1 < d := by omega
              rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]; omega
          have h1 : (⟨((rev ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = rev i :=
            Fin.ext (by dsimp [rev]; exact hnext)
          simp only [Function.Embedding.trans_apply, h1, Finset.pair_comm]
      · intro i
        have hi := i.isLt
        have hnext : ((d - 1 - (i.val + 1) % d) + 1) % d = d - 1 - i.val := by
          by_cases h1 : i.val + 1 = d
          · rw [h1, Nat.mod_self]; simp; rw [show d - 1 + 1 = d by omega, Nat.mod_self]; omega
          · have h1lt : i.val + 1 < d := by omega
            rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : (⟨((rev ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = rev i :=
          Fin.ext (by dsimp [rev]; exact hnext)
        have h := hneg (rev ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
        rw [h1] at h
        simp only [Function.Embedding.trans_apply]
        rw [det2_swap]; linarith
  obtain ⟨cOrd, hcOrd_ne, hlink_ord, hdet_pos⟩ := hex_ord
  -- Reindex `∑ t ∈ F.filter (v ∈ ·), triAngle π₂ t v` as `∑ i : Fin d, posAngle (w i) (w ((i+1)%d))`!
  have hbij_faces : F.filter (fun t => v ∈ t) =
      Finset.univ.image (fun i : Fin d =>
        ({v, cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11))) := by
    ext t; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨htF, hvt⟩
      have he : t.erase v ∈ linkEdges F v :=
        Finset.mem_image.mpr ⟨t, mem_filter.mpr ⟨htF, hvt⟩, rfl⟩
      rw [hlink_ord] at he
      simp only [mem_image, mem_univ, true_and] at he
      obtain ⟨i, hi⟩ := he
      exact ⟨i, by rw [← Finset.insert_erase hvt, ← hi]⟩
    · rintro ⟨i, rfl⟩
      have he : ({cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
        rw [hlink_ord]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [linkEdges, mem_image, mem_filter] at he
      obtain ⟨t, ⟨htF, hvt⟩, her⟩ := he
      have hteq : t = {v, cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        rw [← Finset.insert_erase hvt, her]
      rw [← hteq]; exact ⟨htF, hvt⟩
  have hinj_faces : Set.InjOn (fun i : Fin d =>
      ({v, cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11))) ↑(Finset.univ : Finset (Fin d)) := by
    intro i _ j _ heq
    -- Both `{cOrd i, cOrd (i+1)}` and `{cOrd j, cOrd (j+1)}` are equal (after erasing `v`)!
    have her_eq : ({cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) =
                  {cOrd j, cOrd ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
      have h1 : ({v, cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)).erase v =
          {cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        rw [Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hcOrd_ne _).symm, (hcOrd_ne _).symm⟩)]
      have h2 : ({v, cOrd j, cOrd ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)).erase v =
          {cOrd j, cOrd ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} := by
        rw [Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hcOrd_ne _).symm, (hcOrd_ne _).symm⟩)]
      dsimp only at heq
      rw [← h1, ← h2, heq]
    -- On a cycle of length `d ≥ 3`, `{i, (i+1)%d} = {j, (j+1)%d}` implies `i = j`!
    have hi_in : cOrd i ∈ ({cOrd j, cOrd ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) := by
      rw [← her_eq]; simp
    have hi1_in : cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈
        ({cOrd j, cOrd ⟨(j.val + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) := by
      rw [← her_eq]; simp
    simp only [mem_insert, mem_singleton] at hi_in hi1_in
    have hA : i.val = j.val ∨ i.val = (j.val + 1) % d := by
      rcases hi_in with h' | h'
      · left; exact congrArg Fin.val (cOrd.injective h')
      · right; exact congrArg Fin.val (cOrd.injective h')
    have hB : (i.val + 1) % d = j.val ∨ (i.val + 1) % d = (j.val + 1) % d := by
      rcases hi1_in with h' | h'
      · left; exact congrArg Fin.val (cOrd.injective h')
      · right; exact congrArg Fin.val (cOrd.injective h')
    rcases hA with h1 | h1
    · exact Fin.ext h1
    · rcases hB with h2 | h2
      · exfalso
        -- `i = (j+1)%d` and `(i+1)%d = j`, so `(j+2)%d = j`, impossible for `d ≥ 3`!
        have hmod2 : (j.val + 2) % d = j.val := by
          have : (j.val + 2) % d = ((j.val + 1) % d + 1) % d := by
            rw [show j.val + 2 = (j.val + 1) + 1 by omega, Nat.add_mod (j.val + 1) 1 d,
              Nat.mod_eq_of_lt (by omega : 1 < d)]
          rw [this, ← h1, h2]
        by_cases hlt : j.val + 2 < d
        · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
        · have : (j.val + 2) % d = j.val + 2 - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hmod2; omega
      · exfalso
        -- `i = (j+1)%d` and `(i+1)%d = (j+1)%d`, so `i = (i+1)%d`, impossible!
        rw [← h1] at h2
        by_cases hlt : i.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have : i.val + 1 = d := by omega
          rw [this, Nat.mod_self] at h2; omega
  rw [hbij_faces, Finset.sum_image hinj_faces]
  have hterm : ∀ i : Fin d,
      triAngle π₂ ({v, cOrd i, cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩}) v =
      posAngle (sub2 (π₂ (cOrd i)) (π₂ v)) (sub2 (π₂ (cOrd ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) (π₂ v)) := by
    intro i
    apply triAngle_eq_posAngle _ (hdet_pos i)
    rw [Finset.erase_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hcOrd_ne _).symm, (hcOrd_ne _).symm⟩)]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  -- Apply `cycle_angle_sum_two_pi`!
  apply cycle_angle_sum_two_pi hd (fun i => sub2 (π₂ (cOrd i)) (π₂ v))
  · intro i; simpa [det2, sub2] using hdet_pos i
  · -- No-sector condition: lift `w 0 = s • w r + t • w (r+1)` back to 3D and apply `no_link_vertex_in_face_sector`!
    intro r hr1 hr2 s t hs_nn ht_nn hst_pos hx hy
    set u0 := cOrd ⟨0, by omega⟩
    set a := cOrd ⟨r, by omega⟩
    set b := cOrd ⟨r + 1, hr2⟩
    have hu0_ne_a : u0 ≠ a := cOrd.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hu0_ne_b : u0 ≠ b := cOrd.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hab_link : ({a, b} : Finset (Fin 11)) ∈ linkEdges F v := by
      rw [hlink_ord]
      refine Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, ?_⟩
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rw [hfin]
    have hu0_lv : u0 ∈ linkVerts F v := by
      have he : ({u0, cOrd ⟨1 % d, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 11)) ∈ linkEdges F v := by
        rw [hlink_ord]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))
      exact (link_two_regular hs hnc hc hball v).2.1 _ he |>.2.2 (by simp)
    -- Lift the 2D identity `π₂ u0 - π₂ v = s (π₂ a - π₂ v) + t (π₂ b - π₂ v)` to 3D:
    -- Since `dot n₀ (schlegel3 x - schlegel3 v) = 0`, we get exact 3D equality:
    -- `schlegel3 u0 - schlegel3 v = s (schlegel3 a - schlegel3 v) + t (schlegel3 b - schlegel3 v)`!
    have hsch_eq : ∀ k : Fin 3,
        schlegel3 n₀ O δ (p u0) k - schlegel3 n₀ O δ (p v) k =
        s * (schlegel3 n₀ O δ (p a) k - schlegel3 n₀ O δ (p v) k) +
        t * (schlegel3 n₀ O δ (p b) k - schlegel3 n₀ O δ (p v) k) := by
      have hplane : ∀ x : Dir, 0 < dot n₀ (sub3 O x) → dot n₀ (schlegel3 n₀ O δ x) = h₀ := by
        intro x hx
        simp only [schlegel3, dot_add_right, dot_smul_right, hn₀O]
        have hsub : dot n₀ (sub3 x O) = -dot n₀ (sub3 O x) := by simp only [dot_sub_right]; ring
        rw [hsub]; field_simp [hx.ne']; ring
      let L3 : Dir := sub3 (schlegel3 n₀ O δ (p u0)) (schlegel3 n₀ O δ (p v))
      let R3 : Dir := add3 (smul3 s (sub3 (schlegel3 n₀ O δ (p a)) (schlegel3 n₀ O δ (p v))))
                           (smul3 t (sub3 (schlegel3 n₀ O δ (p b)) (schlegel3 n₀ O δ (p v))))
      have h1 : dot e₁ L3 = dot e₁ R3 := by
        simp only [L3, R3, dot_sub_right, dot_add_right, dot_smul_right]; exact hx
      have h2 : dot e₂ L3 = dot e₂ R3 := by
        simp only [L3, R3, dot_sub_right, dot_add_right, dot_smul_right]; exact hy
      have h3 : dot n₀ L3 = dot n₀ R3 := by
        simp only [L3, R3, dot_sub_right, dot_add_right, dot_smul_right,
          hplane (p u0) (hD_pos u0), hplane (p v) (hD_pos v),
          hplane (p a) (hD_pos a), hplane (p b) (hD_pos b)]; ring
      have heq3 : L3 = R3 := by
        have hl := onb_expand h11 h22 hn₀_u h12 h1n h2n L3
        have hr := onb_expand h11 h22 hn₀_u h12 h1n h2n R3
        rw [h1, h2, h3] at hl; exact hl.trans hr.symm
      intro k; exact congrFun heq3 k
    -- Rearrange `hsch_eq` into `p u0 - p v = α (p a - p v) + β (p b - p v) + γ (p v - O)`!
    let D0 := dot n₀ (sub3 O (p u0))
    let Dv := dot n₀ (sub3 O (p v))
    let Da := dot n₀ (sub3 O (p a))
    let Db := dot n₀ (sub3 O (p b))
    let α := s * D0 / Da
    let β := t * D0 / Db
    let γ := (s * D0 / Da + t * D0 / Db - 1) - (s + t - 1) * D0 / Dv
    have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg hs_nn (hD_pos u0).le) (hD_pos a).le
    have hβ_nn : 0 ≤ β := div_nonneg (mul_nonneg ht_nn (hD_pos u0).le) (hD_pos b).le
    have h3d_rel : ∀ k : Fin 3,
        p u0 k - p v k = α * (p a k - p v k) + β * (p b k - p v k) + γ * (p v k - O k) := by
      intro k
      have hk := hsch_eq k
      simp only [schlegel3, add3, sub3, smul3] at hk
      change O k + δ / D0 * (p u0 k - O k) - (O k + δ / Dv * (p v k - O k)) =
        s * (O k + δ / Da * (p a k - O k) - (O k + δ / Dv * (p v k - O k))) +
        t * (O k + δ / Db * (p b k - O k) - (O k + δ / Dv * (p v k - O k))) at hk
      dsimp [α, β, γ]
      have hD0' : D0 ≠ 0 := (hD_pos u0).ne'
      have hDv' : Dv ≠ 0 := (hD_pos v).ne'
      have hDa' : Da ≠ 0 := (hD_pos a).ne'
      have hDb' : Db ≠ 0 := (hD_pos b).ne'
      field_simp [hD0', hDv', hDa', hDb'] at hk
      field_simp [hDv', hDa', hDb']
      apply mul_left_cancel₀ hδ_pos.ne'
      linear_combination hk
    -- Wait: simplify `linear_combination` cleanly by multiplying `hk` by `D0 / δ`:
    -- Prove `γ = 0` using the facet `S'` of `{v, a, b}` and a facet `S₀'` of `{v, u0}`!
    have hγ0 : γ = 0 := by
      have hdot_rel : ∀ d : Dir, dot d (sub3 (p u0) (p v)) =
          α * dot d (sub3 (p a) (p v)) + β * dot d (sub3 (p b) (p v)) + γ * dot d (sub3 (p v) O) := by
        intro d
        have h0 := h3d_rel 0; have h1 := h3d_rel 1; have h2 := h3d_rel 2
        simp only [dot, sub3, Fin.sum_univ_three]
        linear_combination d 0 * h0 + d 1 * h1 + d 2 * h2
      -- Facet `S' ≠ S₀` containing `{v, a, b}` gives `γ ≤ 0`!
      have hγ_le : γ ≤ 0 := by
        have hab_l := hab_link
        simp only [linkEdges, mem_image, mem_filter, F, listToTriangulation, List.mem_toFinset,
          List.mem_map] at hab_l
        obtain ⟨_, ⟨⟨fab, hfab, rfl⟩, hvfab⟩, herab⟩ := hab_l
        obtain ⟨Sab, hFab, hfabS⟩ := (mem_hullFaces_iff p fab).mp hfab
        obtain ⟨_, hle_ab, hSab⟩ := facetNormal_spec hFab
        have hsub_ab := (facetFan_face_card_three hFab hfabS).2
        have hSab_ne0 : Sab ≠ S₀ := fun h => hv_not_S₀ (h ▸ hsub_ab hvfab)
        have hna_eq : dot (facetNormal p Sab hFab) (sub3 (p a) (p v)) = 0 := by
          have ha_in : a ∈ faceToFinset fab := (mem_erase.mp (by rw [herab]; simp)).2
          simp only [dot_sub_right, (hSab a).mp (hsub_ab ha_in), (hSab v).mp (hsub_ab hvfab), sub_self]
        have hnb_eq : dot (facetNormal p Sab hFab) (sub3 (p b) (p v)) = 0 := by
          have hb_in : b ∈ faceToFinset fab := (mem_erase.mp (by rw [herab]; simp)).2
          simp only [dot_sub_right, (hSab b).mp (hsub_ab hb_in), (hSab v).mp (hsub_ab hvfab), sub_self]
        have hnu0_le : dot (facetNormal p Sab hFab) (sub3 (p u0) (p v)) ≤ 0 := by
          simp only [dot_sub_right, (hSab v).mp (hsub_ab hvfab)]; linarith [hle_ab u0]
        have hnvO_pos : 0 < dot (facetNormal p Sab hFab) (sub3 (p v) O) := by
          simp only [dot_sub_right, (hSab v).mp (hsub_ab hvfab)]; linarith [hO_neg Sab hFab hSab_ne0]
        have hrel := hdot_rel (facetNormal p Sab hFab)
        rw [hna_eq, hnb_eq, mul_zero, mul_zero, zero_add, zero_add] at hrel
        nlinarith only [hrel, hnu0_le, hnvO_pos]
      -- Facet `Su0 ≠ S₀` containing `{v, u0}` gives `0 ≤ γ`!
      have hγ_ge : 0 ≤ γ := by
        have hu0_lv' := hu0_lv
        simp only [linkVerts, mem_biUnion, mem_filter, F, listToTriangulation, List.mem_toFinset,
          List.mem_map] at hu0_lv'
        obtain ⟨_, ⟨⟨fu0, hfu0, rfl⟩, hvfu0⟩, hu0e⟩ := hu0_lv'
        obtain ⟨Su0, hFu0, hfu0S⟩ := (mem_hullFaces_iff p fu0).mp hfu0
        obtain ⟨_, hle_u0, hSu0⟩ := facetNormal_spec hFu0
        have hsub_u0 := (facetFan_face_card_three hFu0 hfu0S).2
        have hSu0_ne0 : Su0 ≠ S₀ := fun h => hv_not_S₀ (h ▸ hsub_u0 hvfu0)
        have hnu0_eq : dot (facetNormal p Su0 hFu0) (sub3 (p u0) (p v)) = 0 := by
          simp only [dot_sub_right, (hSu0 u0).mp (hsub_u0 (mem_erase.mp hu0e).2),
            (hSu0 v).mp (hsub_u0 hvfu0), sub_self]
        have hna_le : dot (facetNormal p Su0 hFu0) (sub3 (p a) (p v)) ≤ 0 := by
          simp only [dot_sub_right, (hSu0 v).mp (hsub_u0 hvfu0)]; linarith [hle_u0 a]
        have hnb_le : dot (facetNormal p Su0 hFu0) (sub3 (p b) (p v)) ≤ 0 := by
          simp only [dot_sub_right, (hSu0 v).mp (hsub_u0 hvfu0)]; linarith [hle_u0 b]
        have hnvO_pos : 0 < dot (facetNormal p Su0 hFu0) (sub3 (p v) O) := by
          simp only [dot_sub_right, (hSu0 v).mp (hsub_u0 hvfu0)]; linarith [hO_neg Su0 hFu0 hSu0_ne0]
        have hrel := hdot_rel (facetNormal p Su0 hFu0)
        rw [hnu0_eq] at hrel
        nlinarith only [hrel, hα_nn, hβ_nn, hna_le, hnb_le, hnvO_pos]
      exact le_antisymm hγ_le hγ_ge
    -- Now `p u0 - p v = α (p a - p v) + β (p b - p v)` with `α ≥ 0, β ≥ 0`!
    have h3d_clean : ∀ k : Fin 3, p u0 k - p v k = α * (p a k - p v k) + β * (p b k - p v k) := by
      intro k; have := h3d_rel k; rw [hγ0, zero_mul, add_zero] at this; exact this
    -- Neither `α = 0` nor `β = 0` (contradicts `three_unit_affineIndependent`)!
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα_nn with hα0 | hαp
      · exfalso
        have hind := three_unit_affineIndependent
          (dot_self_eq_one hs v) (dot_self_eq_one hs u0) (dot_self_eq_one hs b)
          (hnc v u0 (hcOrd_ne _).symm) (hnc v b (hcOrd_ne _).symm) (hnc u0 b hu0_ne_b)
        rw [affineIndependent_iff] at hind
        let w' : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => β - 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -β
        have hw_sum : ∑ k : Fin 3, w' k = 0 := by simp only [Fin.sum_univ_three, w']; ring
        have hw_vec : ∑ k : Fin 3, w' k • (![(toLp 2 (p v) : E3), toLp 2 (p u0), toLp 2 (p b)] k) = 0 := by
          ext k; have hk := h3d_clean k; rw [← hα0, zero_mul, zero_add] at hk
          simp only [Fin.sum_univ_three, w', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; linarith
        have h1 := hind Finset.univ w' hw_sum hw_vec 1 (Finset.mem_univ 1)
        simp [w'] at h1
      · exact hαp
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ_nn with hβ0 | hβp
      · exfalso
        have hind := three_unit_affineIndependent
          (dot_self_eq_one hs v) (dot_self_eq_one hs u0) (dot_self_eq_one hs a)
          (hnc v u0 (hcOrd_ne _).symm) (hnc v a (hcOrd_ne _).symm) (hnc u0 a hu0_ne_a)
        rw [affineIndependent_iff] at hind
        let w' : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => α - 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -α
        have hw_sum : ∑ k : Fin 3, w' k = 0 := by simp only [Fin.sum_univ_three, w']; ring
        have hw_vec : ∑ k : Fin 3, w' k • (![(toLp 2 (p v) : E3), toLp 2 (p u0), toLp 2 (p a)] k) = 0 := by
          ext k; have hk := h3d_clean k; rw [← hβ0, zero_mul, add_zero] at hk
          simp only [Fin.sum_univ_three, w', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; linarith
        have h1 := hind Finset.univ w' hw_sum hw_vec 1 (Finset.mem_univ 1)
        simp [w'] at h1
      · exact hβp
    -- Now `α > 0, β > 0` puts `u0` strictly inside the `vfigCoord` sector of `{a, b}`: contradicts `no_link_vertex_in_face_sector`!
    obtain ⟨ev1, hev1, hvev1⟩ := exists_unit_orth (p v) (dot_self_eq_one hs v)
    let ev2 := cross3 (p v) ev1
    have hev2 : dot ev2 ev2 = 1 := by simp only [ev2, dot_cross_self, dot_self_eq_one hs v, hev1, hvev1]; ring
    have hev12 : dot ev1 ev2 = 0 := dot_cross_right (p v) ev1
    have hev1v : dot ev1 (p v) = 0 := (dot_comm ev1 (p v)).trans hvev1
    have hev2v : dot ev2 (p v) = 0 := by dsimp only [ev2]; rw [dot_comm, dot_cross_left]
    have hd_u0 : 0 < 1 - dot (p v) (p u0) :=
      sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs u0) (hnc v u0 (hcOrd_ne _).symm))
    have hd_a : 0 < 1 - dot (p v) (p a) :=
      sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs a) (hnc v a (hcOrd_ne _).symm))
    have hd_b : 0 < 1 - dot (p v) (p b) :=
      sub_pos.mpr (unit_dot_lt_one_of_ne (dot_self_eq_one hs v) (dot_self_eq_one hs b) (hnc v b (hcOrd_ne _).symm))
    let s' := α * (1 - dot (p v) (p a)) / (1 - dot (p v) (p u0))
    let t' := β * (1 - dot (p v) (p b)) / (1 - dot (p v) (p u0))
    have hs'_pos : 0 < s' := div_pos (mul_pos hα_pos hd_a) hd_u0
    have ht'_pos : 0 < t' := div_pos (mul_pos hβ_pos hd_b) hd_u0
    have hq_rel1 : (vfigCoord p v ev1 ev2 u0).1 = s' * (vfigCoord p v ev1 ev2 a).1 + t' * (vfigCoord p v ev1 ev2 b).1 := by
      have hdot : dot ev1 (p u0) = α * dot ev1 (p a) + β * dot ev1 (p b) := by
        have h0 := h3d_clean 0; have h1 := h3d_clean 1; have h2 := h3d_clean 2
        have h1v0 := hev1v; simp only [dot, Fin.sum_univ_three] at h1v0 ⊢
        linear_combination ev1 0 * h0 + ev1 1 * h1 + ev1 2 * h2 + (1 - α - β) * h1v0
      simp only [vfigCoord, s', t', hdot]
      field_simp [hd_u0.ne', hd_a.ne', hd_b.ne']
    have hq_rel2 : (vfigCoord p v ev1 ev2 u0).2 = s' * (vfigCoord p v ev1 ev2 a).2 + t' * (vfigCoord p v ev1 ev2 b).2 := by
      have hdot : dot ev2 (p u0) = α * dot ev2 (p a) + β * dot ev2 (p b) := by
        have h0 := h3d_clean 0; have h1 := h3d_clean 1; have h2 := h3d_clean 2
        have h2v0 := hev2v; simp only [dot, Fin.sum_univ_three] at h2v0 ⊢
        linear_combination ev2 0 * h0 + ev2 1 * h1 + ev2 2 * h2 + (1 - α - β) * h2v0
      simp only [vfigCoord, s', t', hdot]
      field_simp [hd_u0.ne', hd_a.ne', hd_b.ne']
    have hdet_ab_ne : det2 (0, 0) (vfigCoord p v ev1 ev2 a) (vfigCoord p v ev1 ev2 b) ≠ 0 := by
      intro hz
      -- If `det2 (0,0) qa qb = 0`, then `det2 (0,0) (vfigCoord a) (vfigCoord b) = 0`,
      -- which means `p v, p a, p b` are coplanar with `0`, contradicting `support_height_pos_of_ball`!
      have hab_l := hab_link
      simp only [linkEdges, mem_image, mem_filter, F, listToTriangulation, List.mem_toFinset,
        List.mem_map] at hab_l
      obtain ⟨_, ⟨⟨fab, hfab, rfl⟩, hvfab⟩, herab⟩ := hab_l
      obtain ⟨Sab, hFab, hfabS⟩ := (mem_hullFaces_iff p fab).mp hfab
      obtain ⟨hn_ab, hle_ab, hSab⟩ := facetNormal_spec hFab
      have hhab_pos := hc.trans_le (facet_height_bounds hs hnc hc hball hFab.1 hn_ab hle_ab hSab).1
      have hsub_ab := (facetFan_face_card_three hFab hfabS).2
      have hnv : dot (facetNormal p Sab hFab) (p v) = facetHeight p Sab hFab := (hSab v).mp (hsub_ab hvfab)
      have ha_er : a ∈ (faceToFinset fab).erase v := by rw [herab]; simp
      have hb_er : b ∈ (faceToFinset fab).erase v := by rw [herab]; simp
      have hLa := (vfig_support_ineq hs hnc hev1 hev2 hev12 hev1v hev2v hnv hle_ab (mem_erase.mp ha_er).1).2.mpr
        ((hSab a).mp (hsub_ab (mem_erase.mp ha_er).2))
      have hLb := (vfig_support_ineq hs hnc hev1 hev2 hev12 hev1v hev2v hnv hle_ab (mem_erase.mp hb_er).1).2.mpr
        ((hSab b).mp (hsub_ab (mem_erase.mp hb_er).2))
      -- From `hLa`, `hLb`, and `det2 = 0`: `qa = qb`!
      have hqeq : vfigCoord p v ev1 ev2 a = vfigCoord p v ev1 ev2 b := by
        set qa := vfigCoord p v ev1 ev2 a; set qb := vfigCoord p v ev1 ev2 b
        have hcr : qa.1 * qb.2 = qa.2 * qb.1 := by simp only [det2] at hz; linarith
        ext
        · have : (qa.1 - qb.1) * facetHeight p Sab hFab = 0 := by
            linear_combination -qa.1 * hLb + qb.1 * hLa + dot ev2 (facetNormal p Sab hFab) * hcr
          rcases mul_eq_zero.mp this with h' | h' <;> linarith
        · have : (qa.2 - qb.2) * facetHeight p Sab hFab = 0 := by
            linear_combination -qa.2 * hLb + qb.2 * hLa - dot ev1 (facetNormal p Sab hFab) * hcr
          rcases mul_eq_zero.mp this with h' | h' <;> linarith
      have ha_lv : a ∈ linkVerts F v := (link_two_regular hs hnc hc hball v).2.1 _ hab_link |>.2.2 (by simp)
      have hb_lv : b ∈ linkVerts F v := (link_two_regular hs hnc hc hball v).2.1 _ hab_link |>.2.2 (by simp)
      have hab_ne : a ≠ b := cOrd.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      exact hab_ne (vfigDir_inj hs hnc hc hball hev1 hev2 hev12 hev1v hev2v ha_lv hb_lv (by simp [vfigDir, hqeq]))
    rcases lt_or_gt_of_ne hdet_ab_ne with hneg | hpos
    · refine no_link_vertex_in_face_sector hs hnc hc hball hev1 hev2 hev12 hev1v hev2v
        (Finset.pair_comm a b ▸ hab_link) hu0_lv hu0_ne_b hu0_ne_a
        (by rw [det2_swap]; linarith) ?_ ?_
      · simp only [det2, hq_rel1, hq_rel2]; rw [det2_swap] at hneg; simp only [det2] at hneg
        have : (vfigCoord p v ev1 ev2 b).1 * (s' * (vfigCoord p v ev1 ev2 a).2 + t' * (vfigCoord p v ev1 ev2 b).2) -
               (vfigCoord p v ev1 ev2 b).2 * (s' * (vfigCoord p v ev1 ev2 a).1 + t' * (vfigCoord p v ev1 ev2 b).1) =
               s' * ((vfigCoord p v ev1 ev2 b).1 * (vfigCoord p v ev1 ev2 a).2 -
                     (vfigCoord p v ev1 ev2 b).2 * (vfigCoord p v ev1 ev2 a).1) := by ring
        nlinarith only [this, hs'_pos, hneg]
      · simp only [det2, hq_rel1, hq_rel2]; rw [det2_swap] at hneg; simp only [det2] at hneg
        have : (s' * (vfigCoord p v ev1 ev2 a).1 + t' * (vfigCoord p v ev1 ev2 b).1) * (vfigCoord p v ev1 ev2 a).2 -
               (s' * (vfigCoord p v ev1 ev2 a).2 + t' * (vfigCoord p v ev1 ev2 b).2) * (vfigCoord p v ev1 ev2 a).1 =
               t' * ((vfigCoord p v ev1 ev2 b).1 * (vfigCoord p v ev1 ev2 a).2 -
                     (vfigCoord p v ev1 ev2 b).2 * (vfigCoord p v ev1 ev2 a).1) := by ring
        nlinarith only [this, ht'_pos, hneg]
    · refine no_link_vertex_in_face_sector hs hnc hc hball hev1 hev2 hev12 hev1v hev2v
        hab_link hu0_lv hu0_ne_a hu0_ne_b hpos ?_ ?_
      · simp only [det2, hq_rel1, hq_rel2] at hpos ⊢
        have : (vfigCoord p v ev1 ev2 a).1 * (s' * (vfigCoord p v ev1 ev2 a).2 + t' * (vfigCoord p v ev1 ev2 b).2) -
               (vfigCoord p v ev1 ev2 a).2 * (s' * (vfigCoord p v ev1 ev2 a).1 + t' * (vfigCoord p v ev1 ev2 b).1) =
               t' * ((vfigCoord p v ev1 ev2 a).1 * (vfigCoord p v ev1 ev2 b).2 -
                     (vfigCoord p v ev1 ev2 a).2 * (vfigCoord p v ev1 ev2 b).1) := by ring
        nlinarith only [this, ht'_pos, hpos]
      · simp only [det2, hq_rel1, hq_rel2] at hpos ⊢
        have : (s' * (vfigCoord p v ev1 ev2 a).1 + t' * (vfigCoord p v ev1 ev2 b).1) * (vfigCoord p v ev1 ev2 b).2 -
               (s' * (vfigCoord p v ev1 ev2 a).2 + t' * (vfigCoord p v ev1 ev2 b).2) * (vfigCoord p v ev1 ev2 b).1 =
               s' * ((vfigCoord p v ev1 ev2 a).1 * (vfigCoord p v ev1 ev2 b).2 -
                     (vfigCoord p v ev1 ev2 a).2 * (vfigCoord p v ev1 ev2 b).1) := by ring
        nlinarith only [this, hs'_pos, hpos]

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_sum_interior
