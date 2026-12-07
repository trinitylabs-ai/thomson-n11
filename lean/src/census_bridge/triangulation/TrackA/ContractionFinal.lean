import census_bridge.triangulation.TrackA.ContractionLinks
import Mathlib.Tactic

/-!
# Track A: Remaining link-cycle cases (`a₀`, `b₀`, `v₀`) and `simplicialSphere_contractFaces`

Completes Condition 3 (`link_single_cycle`) for `contractFaces v₀ F` and proves the full
contraction preservation theorem `simplicialSphere_contractFaces`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

open Finset

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

/-- Case B: link of `u₀ ∈ {a₀, b₀}` shortens by 1 (from `d ≥ 4` to `d - 1 ≥ 3`). -/
lemma link_single_cycle_ab (S : ContractibleSetup F v₀ a₀ b₀)
    {u₀ : Fin m} (hvu : v₀ ≠ u₀) (hu_ab : u₀ = a₀ ∨ u₀ = b₀)
    (hfu : ({v₀.castSucc, Fin.last m, u₀.castSucc} : Finset (Fin (m + 1))) ∈ F) :
    IsSingleCycle (contractFaces v₀ F) u₀ := by
  let u := u₀.castSucc
  obtain ⟨d, hd, c0, hc0u, hlink0⟩ := S.hSphere.link_single_cycle u
  have hvw_link : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ∈ linkEdges F u := by
    simp only [linkEdges, mem_image, mem_filter]
    refine ⟨{v₀.castSucc, Fin.last m, u}, ⟨hfu, by simp⟩, ?_⟩
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxu, rfl | rfl | rfl⟩
      · left; rfl
      · right; rfl
      · exact (hxu rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨fun h => hvu (Fin.castSucc_inj.mp h), Or.inl rfl⟩
      · exact ⟨(Fin.castSucc_ne_last u₀).symm, Or.inr (Or.inl rfl)⟩
  obtain ⟨c, hc0, hc1, hcu, hlink⟩ :=
    normalize_cycle_at_edge hd hc0u hlink0 (Fin.castSucc_ne_last v₀) hvw_link
  -- First show `4 ≤ d` (otherwise `c 2` gives a closed tetrahedron on `{v, w, a, b}`).
  have hd4 : 4 ≤ d := by
    by_contra hlt
    have hd3 : d = 3 := by omega
    subst hd3
    let x := c ⟨2, by decide⟩
    have hx_ne_v : x ≠ v₀.castSucc := fun h => by
      have := c.injective (h.trans hc0.symm); simp at this
    have hx_ne_w : x ≠ Fin.last m := fun h => by
      have := c.injective (h.trans hc1.symm); simp at this
    have hx_ne_u : x ≠ u := hcu ⟨2, by decide⟩
    have hfx_w : ({u, Fin.last m, x} : Finset (Fin (m + 1))) ∈ F := by
      have h1 := linkFace_mem (show 3 ≤ 3 by decide) hlink ⟨1, by decide⟩
      have h2 : nextFin (show 0 < 3 by decide) ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
      rw [linkFace, h2, hc1] at h1
      exact h1
    have hfx_v : ({u, x, v₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
      have h1 := linkFace_mem (show 3 ≤ 3 by decide) hlink ⟨2, by decide⟩
      have h2 : nextFin (show 0 < 3 by decide) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
      rw [linkFace, h2, hc0] at h1
      exact h1
    have hxv : x ∈ linkVerts F v₀.castSucc := by
      simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
      exact ⟨{u, x, v₀.castSucc}, ⟨hfx_v, by simp⟩, hx_ne_v, by simp⟩
    have hxw : x ∈ linkVerts F (Fin.last m) := by
      simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
      exact ⟨{u, Fin.last m, x}, ⟨hfx_w, by simp⟩, hx_ne_w, by simp⟩
    have hxc := S.hcommon x hxv hxw
    have hm4 := S.hm4
    rcases hu_ab with hu_a | hu_b
    · have hxb : x = b₀.castSucc := hxc.resolve_left (by rw [← hu_a]; exact hx_ne_u)
      exact no_closed_tetrahedron (by omega : 5 ≤ m + 1) S.hSphere
        (Fin.castSucc_ne_last v₀) (fun h => S.hv_ne_a (Fin.castSucc_inj.mp h))
        (fun h => S.hv_ne_b (Fin.castSucc_inj.mp h))
        (Fin.castSucc_ne_last a₀).symm (Fin.castSucc_ne_last b₀).symm
        (fun h => S.ha_ne_b (Fin.castSucc_inj.mp h)) S.hfa S.hfb
        (by convert hfx_v using 1; rw [hxb, show u = a₀.castSucc by simp [u, hu_a]]; ext z; simp; tauto)
        (by convert hfx_w using 1; rw [hxb, show u = a₀.castSucc by simp [u, hu_a]]; ext z; simp; tauto)
    · have hxa : x = a₀.castSucc := hxc.resolve_right (by rw [← hu_b]; exact hx_ne_u)
      exact no_closed_tetrahedron (by omega : 5 ≤ m + 1) S.hSphere
        (Fin.castSucc_ne_last v₀) (fun h => S.hv_ne_a (Fin.castSucc_inj.mp h))
        (fun h => S.hv_ne_b (Fin.castSucc_inj.mp h))
        (Fin.castSucc_ne_last a₀).symm (Fin.castSucc_ne_last b₀).symm
        (fun h => S.ha_ne_b (Fin.castSucc_inj.mp h)) S.hfa S.hfb
        (by convert hfx_v using 1; rw [hxa, show u = b₀.castSucc by simp [u, hu_b]]; ext z; simp; tauto)
        (by convert hfx_w using 1; rw [hxa, show u = b₀.castSucc by simp [u, hu_b]]; ext z; simp; tauto)
  -- Define `c' : Fin (d - 1) ↪ Fin m` sending `0 ↦ v₀` and `i ≥ 1 ↦ contractMap v₀ (c (i + 1))`.
  let cfun : Fin (d - 1) → Fin m := fun i =>
    if i.val = 0 then v₀ else contractMap v₀ (c ⟨i.val + 1, by omega⟩)
  have hcfun_inj : Function.Injective cfun := by
    intro i j heq
    dsimp [cfun] at heq
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [if_pos hi0, if_neg hj0] at heq
      exfalso
      rcases (contractMap_eq_iff v₀ v₀.castSucc (c ⟨j.val + 1, by omega⟩)).mp
        (by simpa using heq) with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · have := c.injective (h1.symm.trans hc0.symm); simp at this
      · have := c.injective (h2.trans hc1.symm); simp at this; omega
      · exact Fin.castSucc_ne_last v₀ h1
    · rw [if_neg hi0, if_pos hj0] at heq
      exfalso
      rcases (contractMap_eq_iff v₀ (c ⟨i.val + 1, by omega⟩) v₀.castSucc).mp
        (by simpa using heq) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have := c.injective (h1.trans hc0.symm); simp at this
      · have := c.injective (h1.trans hc0.symm); simp at this
      · have := c.injective (h1.trans hc1.symm); simp at this; omega
    · rw [if_neg hi0, if_neg hj0] at heq
      rcases (contractMap_eq_iff v₀ (c ⟨i.val + 1, by omega⟩) (c ⟨j.val + 1, by omega⟩)).mp heq with
        h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have := c.injective h1; exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
      · have := c.injective (h1.trans hc0.symm); simp at this
      · have := c.injective (h1.trans hc1.symm); simp at this; omega
  let c' : Fin (d - 1) ↪ Fin m := ⟨cfun, hcfun_inj⟩
  refine ⟨d - 1, by omega, c', ?_, ?_⟩
  · intro i
    dsimp [c', cfun]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0]; exact hvu
    · rw [if_neg hi0]
      intro heq
      rcases (contractMap_eq_iff v₀ (c ⟨i.val + 1, by omega⟩) u).mp (by simpa [u] using heq) with
        h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact hcu ⟨i.val + 1, by omega⟩ h1
      · exact Fin.castSucc_ne_last u₀ h2
      · exact hvu (Fin.castSucc_inj.mp h2).symm
  · -- Show `linkEdges (contractFaces v₀ F) u₀` equals the cycle edges of `c'`.
    have hlink_img : linkEdges (contractFaces v₀ F) u₀ =
        ((linkEdges F u).erase {v₀.castSucc, Fin.last m}).image (fun e => e.image (contractMap v₀)) := by
      ext e'
      simp only [linkEdges, contractFaces, mem_image, mem_filter, mem_erase]
      constructor
      · rintro ⟨_, ⟨⟨f, ⟨hfF, hnotvw⟩, rfl⟩, hu₀⟩, rfl⟩
        have huf : u ∈ f := by
          obtain ⟨y, hyf, hyu⟩ := Finset.mem_image.mp hu₀
          cases y using Fin.lastCases with
          | last => rw [contractMap_last] at hyu; exact (hvu hyu).elim
          | cast y' => rw [contractMap_castSucc] at hyu; subst hyu; exact hyf
        have hinj_f : Set.InjOn (contractMap v₀) (f : Set (Fin (m + 1))) := by
          by_cases hw : Fin.last m ∈ f
          · exact contractMap_injOn_not_v v₀ (fun hv => hnotvw ⟨hv, hw⟩)
          · exact contractMap_injOn_not_last v₀ hw
        have hne_vw : f.erase u ≠ {v₀.castSucc, Fin.last m} := by
          intro heq
          exact hnotvw ⟨Finset.mem_of_mem_erase (by rw [heq]; simp),
            Finset.mem_of_mem_erase (by rw [heq]; simp)⟩
        refine ⟨f.erase u, ⟨hne_vw, f, ⟨hfF, huf⟩, rfl⟩, ?_⟩
        ext z; simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨y, ⟨hyu, hyf⟩, rfl⟩
          refine ⟨fun heq => hyu (hinj_f hyf huf (heq.trans (contractMap_castSucc v₀ u₀).symm)), ⟨y, hyf, rfl⟩⟩
        · rintro ⟨hzu, ⟨y, hyf, rfl⟩⟩
          exact ⟨y, ⟨fun hyu => hzu (by rw [hyu]; exact contractMap_castSucc v₀ u₀), hyf⟩, rfl⟩
      · rintro ⟨_, ⟨hne_vw, f, ⟨hfF, huf⟩, rfl⟩, rfl⟩
        have hnotvw : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
          rintro ⟨hv, hw⟩
          apply hne_vw
          have hsub : ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ⊆ f.erase u := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨fun h => hvu (Fin.castSucc_inj.mp h), hv⟩
            · exact Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last u₀).symm, hw⟩
          have hc2 : (f.erase u).card = 2 := by
            rw [Finset.card_erase_of_mem huf, S.hSphere.all_triangles f hfF]
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [hc2, Finset.card_pair (Fin.castSucc_ne_last v₀)])).symm
        have hinj_f : Set.InjOn (contractMap v₀) (f : Set (Fin (m + 1))) := by
          by_cases hw : Fin.last m ∈ f
          · exact contractMap_injOn_not_v v₀ (fun hv => hnotvw ⟨hv, hw⟩)
          · exact contractMap_injOn_not_last v₀ hw
        refine ⟨f.image (contractMap v₀),
          ⟨⟨f, ⟨hfF, hnotvw⟩, rfl⟩, Finset.mem_image.mpr ⟨u, huf, contractMap_castSucc v₀ u₀⟩⟩, ?_⟩
        ext z; simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨hzu, ⟨y, hyf, rfl⟩⟩
          exact ⟨y, ⟨fun hyu => hzu (by rw [hyu]; exact contractMap_castSucc v₀ u₀), hyf⟩, rfl⟩
        · rintro ⟨y, ⟨hyu, hyf⟩, rfl⟩
          refine ⟨fun heq => hyu (hinj_f hyf huf (heq.trans (contractMap_castSucc v₀ u₀).symm)), ⟨y, hyf, rfl⟩⟩
    rw [hlink_img, hlink]
    ext e'
    simp only [mem_image, mem_erase, mem_univ, true_and, c', Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨hne, k, rfl⟩, rfl⟩
      have hk0 : k.val ≠ 0 := by
        intro h0
        apply hne
        have hn_eq : nextFin (by omega) k = ⟨1, by omega⟩ := by
          ext; simp [nextFin, h0, Nat.mod_eq_of_lt (show 1 < d by omega)]
        have hk_eq : k = ⟨0, by omega⟩ := Fin.ext h0
        rw [hn_eq, hk_eq, hc0, hc1]
      refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
      by_cases hk1 : k.val = 1
      · have hn_eq : nextFin (by omega) k = ⟨2, by omega⟩ := by
          ext; simp [nextFin, hk1, Nat.mod_eq_of_lt (show 2 < d by omega)]
        have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
        have hnxt : (⟨((⟨k.val - 1, by omega⟩ : Fin (d - 1)).val + 1) % (d - 1),
            Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨1, by omega⟩ := by
          ext; simp [hk1, Nat.mod_eq_of_lt (show 1 < d - 1 by omega)]
        rw [hnxt, hn_eq, hk_eq, hc1]
        simp [cfun]
      · by_cases hklast : k.val + 1 = d
        · have hn_eq : nextFin (by omega) k = ⟨0, by omega⟩ := by
            ext; simp [nextFin, hklast]
          have hnxt : (⟨((⟨k.val - 1, by omega⟩ : Fin (d - 1)).val + 1) % (d - 1),
              Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨0, by omega⟩ := by
            ext; simp only []; rw [show k.val - 1 + 1 = d - 1 by omega, Nat.mod_self]
          rw [hn_eq, hc0, hnxt]
          simp only [cfun, show k.val - 1 ≠ 0 by omega, ite_false, ite_true]
          have hk_back : (⟨k.val - 1 + 1, by omega⟩ : Fin d) = k := Fin.ext (by simp; omega)
          rw [hk_back]; simp
        · have hn_eq : nextFin (by omega) k = ⟨k.val + 1, by omega⟩ := by
            ext; simp [nextFin, Nat.mod_eq_of_lt (show k.val + 1 < d by omega)]
          have hnxt : (⟨((⟨k.val - 1, by omega⟩ : Fin (d - 1)).val + 1) % (d - 1),
              Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨k.val, by omega⟩ := by
            ext; simp only []
            rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt (show k.val < d - 1 by omega)]
          rw [hn_eq, hnxt]
          simp only [cfun, show k.val - 1 ≠ 0 by omega, hk0, ite_false]
          have hk_back : (⟨k.val - 1 + 1, by omega⟩ : Fin d) = k := Fin.ext (by simp; omega)
          rw [hk_back]; simp
    · rintro ⟨i, rfl⟩
      refine ⟨{c ⟨i.val + 1, by omega⟩, c (nextFin (by omega) ⟨i.val + 1, by omega⟩)}, ⟨?_, ⟨i.val + 1, by omega⟩, rfl⟩, ?_⟩
      · intro heq
        have hm : c (nextFin (by omega) ⟨i.val + 1, by omega⟩) ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by
          rw [← heq]; simp
        have hmi : c ⟨i.val + 1, by omega⟩ ∈ ({v₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) := by
          rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at hm hmi
        rcases hmi with h1 | h1
        · have := c.injective (h1.trans hc0.symm); simp at this
        · have hi0 : i.val = 0 := by
            have := c.injective (h1.trans hc1.symm); simp at this; omega
          have hn2 : nextFin (show 0 < d by omega) ⟨i.val + 1, by omega⟩ = ⟨2, by omega⟩ := by
            ext; simp [nextFin, hi0, Nat.mod_eq_of_lt (show 2 < d by omega)]
          rw [hn2] at hm
          rcases hm with h2 | h2
          · have := c.injective (h2.trans hc0.symm); simp at this
          · have := c.injective (h2.trans hc1.symm); simp at this
      · by_cases hi0 : i.val = 0
        · have h2 : nextFin (show 0 < d by omega) (⟨i.val + 1, by omega⟩ : Fin d) = ⟨2, by omega⟩ := by
            ext; simp [nextFin, hi0, Nat.mod_eq_of_lt (show 2 < d by omega)]
          have h1 : (⟨i.val + 1, by omega⟩ : Fin d) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
          have h3 : (⟨(i.val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨1, by omega⟩ := by
            ext; simp [hi0, Nat.mod_eq_of_lt (show 1 < d - 1 by omega)]
          rw [h2, h1, hc1, h3]
          simp [cfun, hi0]
        · by_cases hilast : i.val + 1 = d - 1
          · have h2 : nextFin (by omega) (⟨i.val + 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
              ext; simp only [nextFin]; rw [show i.val + 1 + 1 = d by omega, Nat.mod_self]
            have h3 : (⟨(i.val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨0, by omega⟩ := by
              ext; simp [hilast]
            rw [h2, hc0, h3]
            simp only [cfun, hi0, ite_false, ite_true]; simp
          · have h2 : nextFin (by omega) (⟨i.val + 1, by omega⟩ : Fin d) = ⟨i.val + 2, by omega⟩ := by
              ext; simp [nextFin, Nat.mod_eq_of_lt (show i.val + 1 + 1 < d by omega)]
            have h3 : (⟨(i.val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = ⟨i.val + 1, by omega⟩ := by
              ext; simp [Nat.mod_eq_of_lt (show i.val + 1 < d - 1 by omega)]
            rw [h2, h3]
            simp only [cfun, hi0, show i.val + 1 ≠ 0 by omega, ite_false]; simp

end Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.link_single_cycle_ab
