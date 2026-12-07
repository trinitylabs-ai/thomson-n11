import census_bridge.triangulation.TrackA.ContractionFinal
import Mathlib.Tactic

/-!
# Track A: Glued link cycle at `v₀` and full `SimplicialSphere` preservation under contraction

Completes Case C (`link_single_cycle_v`) and assembles:
`simplicialSphere_contractFaces : SimplicialSphere m (contractFaces v₀ F)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

open Finset

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

private lemma prev_of_normalized {n d : ℕ} {F : Triangulation n} {x p q r : Fin n}
    (hd : 3 ≤ d) {c : Fin d ↪ Fin n}
    (hc0 : c ⟨0, by omega⟩ = p) (hc1 : c ⟨1, by omega⟩ = q)
    (hlink : linkEdges F x = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (hqr : q ≠ r) (hpr : p ≠ r)
    (he : ({p, r} : Finset (Fin n)) ∈ linkEdges F x) :
    c ⟨d - 1, by omega⟩ = r := by
  rw [hlink] at he
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
  have hp : p ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
  have hr : r ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
  simp only [mem_insert, mem_singleton] at hp hr
  rcases hp with h1 | h1
  · have hk0 : k = ⟨0, by omega⟩ := c.injective (h1.symm.trans hc0.symm)
    have hn1 : nextFin (by omega) k = ⟨1, by omega⟩ := by
      ext; simp [nextFin, hk0, Nat.mod_eq_of_lt (show 1 < d by omega)]
    rw [hn1, hk0, hc0, hc1] at hr
    rcases hr with rfl | rfl
    · exact (hpr rfl).elim
    · exact (hqr rfl).elim
  · have hnk0 : nextFin (by omega) k = ⟨0, by omega⟩ := c.injective (h1.symm.trans hc0.symm)
    have hk_last : k = ⟨d - 1, by omega⟩ := by
      have := congrArg (prevFin (by omega)) hnk0
      rw [prevFin_nextFin] at this
      rw [this]; ext; simp [prevFin, Nat.mod_eq_of_lt (show d - 1 < d by omega)]
    rw [hnk0, hk_last, hc0] at hr
    rcases hr with hr' | hr'
    · exact hr'.symm
    · exact (hpr hr'.symm).elim

/-- Case C: link of the contracted vertex `v₀` is the glued cycle of length `dv + dw - 4 ≥ 3`. -/
lemma link_single_cycle_v (S : ContractibleSetup F v₀ a₀ b₀) :
    IsSingleCycle (contractFaces v₀ F) v₀ := by
  let v := v₀.castSucc
  let w := Fin.last m
  let a := a₀.castSucc
  let b := b₀.castSucc
  have hvw : v ≠ w := Fin.castSucc_ne_last v₀
  have hva : v ≠ a := fun h => S.hv_ne_a (Fin.castSucc_inj.mp h)
  have hvb : v ≠ b := fun h => S.hv_ne_b (Fin.castSucc_inj.mp h)
  have hwa : w ≠ a := (Fin.castSucc_ne_last a₀).symm
  have hwb : w ≠ b := (Fin.castSucc_ne_last b₀).symm
  have hab : a ≠ b := fun h => S.ha_ne_b (Fin.castSucc_inj.mp h)
  -- Helper: `{y, z} ∈ linkEdges F x` from `{x, y, z} ∈ F`.
  have mk_le : ∀ {x y z : Fin (m + 1)}, x ≠ y → x ≠ z →
      ({x, y, z} : Finset (Fin (m + 1))) ∈ F → ({y, z} : Finset (Fin (m + 1))) ∈ linkEdges F x := by
    intro x y z hxy hxz hf
    simp only [linkEdges, mem_image, mem_filter]
    refine ⟨{x, y, z}, ⟨hf, by simp⟩, ?_⟩
    ext u; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hux, rfl | rfl | rfl⟩
      · exact (hux rfl).elim
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
  -- Normalize `v`'s link cycle at `{w, b}` and `w`'s link cycle at `{v, a}`.
  obtain ⟨dv, hdv, cv0, hcv0, hlv0⟩ := S.hSphere.link_single_cycle v
  obtain ⟨cv, hcv_0, hcv_1, hcv_v, hlv⟩ :=
    normalize_cycle_at_edge hdv hcv0 hlv0 hwb (mk_le hvw hvb S.hfb)
  have hcv_last : cv ⟨dv - 1, by omega⟩ = a :=
    prev_of_normalized hdv hcv_0 hcv_1 hlv hab.symm hwa (mk_le hvw hva S.hfa)
  obtain ⟨dw, hdw, cw0, hcw0, hlw0⟩ := S.hSphere.link_single_cycle w
  obtain ⟨cw, hcw_0, hcw_1, hcw_w, hlw⟩ :=
    normalize_cycle_at_edge hdw hcw0 hlw0 hva
      (mk_le hvw.symm hwa (by convert S.hfa using 1; ext u; simp; tauto))
  have hcw_last : cw ⟨dw - 1, by omega⟩ = b :=
    prev_of_normalized hdw hcw_0 hcw_1 hlw hab hvb
      (mk_le hvw.symm hwb (by convert S.hfb using 1; ext u; simp; tauto))
  -- Show `3 ≤ dv + dw - 4` (otherwise `dv = 3 ∧ dw = 3` gives a closed tetrahedron).
  have hd_ge3 : 3 ≤ dv + dw - 4 := by
    by_contra hlt
    have hdv3 : dv = 3 := by omega
    have hdw3 : dw = 3 := by omega
    subst hdv3; subst hdw3
    have hf_vab : ({v, a, b} : Finset (Fin (m + 1))) ∈ F := by
      have h1 := linkFace_mem (show 3 ≤ 3 by decide) hlv ⟨1, by decide⟩
      have h2 : nextFin (show 0 < 3 by decide) ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
      rw [linkFace, h2, hcv_1, hcv_last] at h1
      convert h1 using 1; ext u; simp; tauto
    have hf_wab : ({w, a, b} : Finset (Fin (m + 1))) ∈ F := by
      have h1 := linkFace_mem (show 3 ≤ 3 by decide) hlw ⟨1, by decide⟩
      have h2 : nextFin (show 0 < 3 by decide) ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
      rw [linkFace, h2, hcw_1, hcw_last] at h1
      exact h1
    have hm4 := S.hm4
    exact no_closed_tetrahedron (by omega : 5 ≤ m + 1) S.hSphere hvw hva hvb hwa hwb hab
      S.hfa S.hfb hf_vab hf_wab
  -- Define the glued cycle `cfun : Fin (dv + dw - 4) → Fin m`.
  let d' := dv + dw - 4
  let cfun : Fin d' → Fin m := fun i =>
    if h : i.val < dv - 2 then contractMap v₀ (cv ⟨i.val + 1, by omega⟩)
    else contractMap v₀ (cw ⟨i.val - (dv - 2) + 1, by omega⟩)
  have hcv_ne_vw : ∀ k : Fin dv, 1 ≤ k.val → cv k ≠ v ∧ cv k ≠ w := by
    intro k hk
    refine ⟨hcv_v k, fun h => ?_⟩
    have := congrArg Fin.val (cv.injective (h.trans hcv_0.symm)); simp at this; omega
  have hcw_ne_vw : ∀ l : Fin dw, 1 ≤ l.val → cw l ≠ v ∧ cw l ≠ w := by
    intro l hl
    refine ⟨fun h => ?_, hcw_w l⟩
    have := congrArg Fin.val (cw.injective (h.trans hcw_0.symm)); simp at this; omega
  have hcfun_inj : Function.Injective cfun := by
    intro i j heq
    dsimp [cfun] at heq
    split_ifs at heq with hi hj hj
    · rcases (contractMap_eq_iff v₀ _ _).mp heq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have := cv.injective h1; exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
      · exact ((hcv_ne_vw ⟨i.val + 1, by omega⟩ (by simp)).1 h1).elim
      · exact ((hcv_ne_vw ⟨i.val + 1, by omega⟩ (by simp)).2 h1).elim
    · exfalso
      rcases (contractMap_eq_iff v₀ _ _).mp heq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have hlv_eq := linkVerts_eq_image_cycle hdv hcv_v hlv
        have hlw_eq := linkVerts_eq_image_cycle hdw hcw_w hlw
        have hcm := S.hcommon (cv ⟨i.val + 1, by omega⟩)
          (by rw [hlv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by rw [h1, hlw_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases hcm with ha_eq | hb_eq
        · have := cv.injective (ha_eq.trans hcv_last.symm); simp at this; omega
        · have := cw.injective (h1.symm.trans (hb_eq.trans hcw_last.symm)); simp at this; omega
      · exact (hcv_ne_vw ⟨i.val + 1, by omega⟩ (by simp)).1 h1
      · exact (hcv_ne_vw ⟨i.val + 1, by omega⟩ (by simp)).2 h1
    · exfalso
      rcases (contractMap_eq_iff v₀ _ _).mp heq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have hlv_eq := linkVerts_eq_image_cycle hdv hcv_v hlv
        have hlw_eq := linkVerts_eq_image_cycle hdw hcw_w hlw
        have hcm := S.hcommon (cv ⟨j.val + 1, by omega⟩)
          (by rw [hlv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by rw [← h1, hlw_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases hcm with ha_eq | hb_eq
        · have := cv.injective (ha_eq.trans hcv_last.symm); simp at this; omega
        · have := cw.injective (h1.trans (hb_eq.trans hcw_last.symm)); simp at this; omega
      · exact (hcw_ne_vw ⟨i.val - (dv - 2) + 1, by omega⟩ (by simp)).1 h1
      · exact (hcw_ne_vw ⟨i.val - (dv - 2) + 1, by omega⟩ (by simp)).2 h1
    · rcases (contractMap_eq_iff v₀ _ _).mp heq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · have := cw.injective h1; exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
      · exact ((hcw_ne_vw ⟨i.val - (dv - 2) + 1, by omega⟩ (by simp)).1 h1).elim
      · exact ((hcw_ne_vw ⟨i.val - (dv - 2) + 1, by omega⟩ (by simp)).2 h1).elim
  let c' : Fin d' ↪ Fin m := ⟨cfun, hcfun_inj⟩
  refine ⟨d', hd_ge3, c', ?_, ?_⟩
  · intro i heq
    dsimp [c', cfun] at heq
    split_ifs at heq with hi
    · rcases (contractMap_eq_iff v₀ _ v).mp (by simpa [v] using heq) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hcv_ne_vw _ (by simp)).1 h1
      · exact (hcv_ne_vw _ (by simp)).1 h1
      · exact (hcv_ne_vw _ (by simp)).2 h1
    · rcases (contractMap_eq_iff v₀ _ v).mp (by simpa [v] using heq) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hcw_ne_vw _ (by simp)).1 h1
      · exact (hcw_ne_vw _ (by simp)).1 h1
      · exact (hcw_ne_vw _ (by simp)).2 h1
  · -- Characterize `linkEdges (contractFaces v₀ F) v₀`.
    have hle_eq : linkEdges (contractFaces v₀ F) v₀ =
        (((linkEdges F v).filter (fun e => w ∉ e)) ∪
          ((linkEdges F w).filter (fun e => v ∉ e))).image (fun e => e.image (contractMap v₀)) := by
      ext e'
      simp only [linkEdges, contractFaces, mem_image, mem_union, mem_filter]
      constructor
      · rintro ⟨_, ⟨⟨f, ⟨hfF, hnotvw⟩, rfl⟩, hv₀⟩, rfl⟩
        have hvw_f : v ∈ f ∨ w ∈ f := by
          obtain ⟨y, hyf, hyv⟩ := Finset.mem_image.mp hv₀
          cases y using Fin.lastCases with
          | last => exact Or.inr hyf
          | cast y' => rw [contractMap_castSucc] at hyv; subst hyv; exact Or.inl hyf
        rcases hvw_f with hvf | hwf
        · have hwf_not : w ∉ f := fun hw' => hnotvw ⟨hvf, hw'⟩
          refine ⟨f.erase v, Or.inl ⟨⟨f, ⟨hfF, hvf⟩, rfl⟩, fun hw' => hwf_not (Finset.mem_of_mem_erase hw')⟩, ?_⟩
          ext z; simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨y, ⟨hyv, hyf⟩, rfl⟩
            refine ⟨fun h => ?_, ⟨y, hyf, rfl⟩⟩
            rcases (contractMap_eq_iff v₀ y v).mp (by simpa [v] using h) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hyv h1
            · exact hyv h1
            · exact hwf_not (by simpa [w, ← h1] using hyf)
          · rintro ⟨hzv, ⟨y, hyf, rfl⟩⟩
            exact ⟨y, ⟨fun hyv => hzv (by rw [hyv]; exact contractMap_castSucc v₀ v₀), hyf⟩, rfl⟩
        · have hvf_not : v ∉ f := fun hv' => hnotvw ⟨hv', hwf⟩
          refine ⟨f.erase w, Or.inr ⟨⟨f, ⟨hfF, hwf⟩, rfl⟩, fun hv' => hvf_not (Finset.mem_of_mem_erase hv')⟩, ?_⟩
          ext z; simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨y, ⟨hyw, hyf⟩, rfl⟩
            refine ⟨fun h => ?_, ⟨y, hyf, rfl⟩⟩
            rcases (contractMap_eq_iff v₀ y w).mp (by simpa [w] using h) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hyw h1
            · exact hvf_not (by simpa [v, ← h1] using hyf)
            · exact hyw h1
          · rintro ⟨hzv, ⟨y, hyf, rfl⟩⟩
            exact ⟨y, ⟨fun hyw => hzv (by rw [hyw]; exact contractMap_last v₀), hyf⟩, rfl⟩
      · rintro ⟨_, (⟨⟨f, ⟨hfF, hvf⟩, rfl⟩, hnotw⟩ | ⟨⟨f, ⟨hfF, hwf⟩, rfl⟩, hnotv⟩), rfl⟩
        · have hwf_not : w ∉ f := fun hw' => hnotw (Finset.mem_erase.mpr ⟨hvw.symm, hw'⟩)
          refine ⟨f.image (contractMap v₀),
            ⟨⟨f, ⟨hfF, fun h => hwf_not h.2⟩, rfl⟩, Finset.mem_image.mpr ⟨v, hvf, contractMap_castSucc v₀ v₀⟩⟩, ?_⟩
          ext z; simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨hzv, ⟨y, hyf, rfl⟩⟩
            exact ⟨y, ⟨fun hyv => hzv (by rw [hyv]; exact contractMap_castSucc v₀ v₀), hyf⟩, rfl⟩
          · rintro ⟨y, ⟨hyv, hyf⟩, rfl⟩
            refine ⟨fun h => ?_, ⟨y, hyf, rfl⟩⟩
            rcases (contractMap_eq_iff v₀ y v).mp (by simpa [v] using h) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hyv h1
            · exact hyv h1
            · exact hwf_not (by simpa [w, ← h1] using hyf)
        · have hvf_not : v ∉ f := fun hv' => hnotv (Finset.mem_erase.mpr ⟨hvw, hv'⟩)
          refine ⟨f.image (contractMap v₀),
            ⟨⟨f, ⟨hfF, fun h => hvf_not h.1⟩, rfl⟩, Finset.mem_image.mpr ⟨w, hwf, contractMap_last v₀⟩⟩, ?_⟩
          ext z; simp only [mem_image, mem_erase]
          constructor
          · rintro ⟨hzv, ⟨y, hyf, rfl⟩⟩
            exact ⟨y, ⟨fun hyw => hzv (by rw [hyw]; exact contractMap_last v₀), hyf⟩, rfl⟩
          · rintro ⟨y, ⟨hyw, hyf⟩, rfl⟩
            refine ⟨fun h => ?_, ⟨y, hyf, rfl⟩⟩
            rcases (contractMap_eq_iff v₀ y w).mp (by simpa [w] using h) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hyw h1
            · exact hvf_not (by simpa [v, ← h1] using hyf)
            · exact hyw h1
    rw [hle_eq, hlv, hlw]
    ext e'
    simp only [mem_image, mem_union, mem_filter, mem_univ, true_and, c', Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, (⟨⟨k, rfl⟩, hnotw⟩ | ⟨⟨l, rfl⟩, hnotv⟩), rfl⟩
      · have hk0 : k.val ≠ 0 := fun h0 => hnotw (by rw [show k = ⟨0, by omega⟩ from Fin.ext h0, hcv_0]; simp)
        have hklast : k.val + 1 ≠ dv := fun hl => hnotw (by
          have hn0 : nextFin (by omega) k = ⟨0, by omega⟩ := by ext; simp [nextFin, hl]
          rw [hn0, hcv_0]; simp)
        have hnk : nextFin (by omega) k = ⟨k.val + 1, by omega⟩ := by
          ext; simp [nextFin, Nat.mod_eq_of_lt (show k.val + 1 < dv by omega)]
        refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
        have hi_lt : k.val - 1 < dv - 2 := by omega
        have hnxt : (⟨((⟨k.val - 1, by omega⟩ : Fin d').val + 1) % d', Nat.mod_lt _ (by omega)⟩ : Fin d') =
            ⟨k.val, by omega⟩ := by
          ext; simp only []
          rw [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt (show k.val < d' by omega)]
        rw [hnk, hnxt]
        simp only [cfun, dif_pos hi_lt]
        have hk_back : (⟨k.val - 1 + 1, by omega⟩ : Fin dv) = k := Fin.ext (by simp; omega)
        rw [hk_back]
        by_cases hmid : k.val < dv - 2
        · rw [dif_pos hmid]; simp
        · rw [dif_neg hmid]
          have hk_end : (⟨k.val + 1, by omega⟩ : Fin dv) = ⟨dv - 1, by omega⟩ := Fin.ext (by simp; omega)
          have hl_start : (⟨k.val - (dv - 2) + 1, by omega⟩ : Fin dw) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk_end, hcv_last, hl_start, hcw_1]; simp
      · have hl0 : l.val ≠ 0 := fun h0 => hnotv (by rw [show l = ⟨0, by omega⟩ from Fin.ext h0, hcw_0]; simp)
        have hllast : l.val + 1 ≠ dw := fun hl => hnotv (by
          have hn0 : nextFin (by omega) l = ⟨0, by omega⟩ := by ext; simp [nextFin, hl]
          rw [hn0, hcw_0]; simp)
        have hnl : nextFin (by omega) l = ⟨l.val + 1, by omega⟩ := by
          ext; simp [nextFin, Nat.mod_eq_of_lt (show l.val + 1 < dw by omega)]
        refine ⟨⟨(dv - 2) + (l.val - 1), by omega⟩, ?_⟩
        have hi_ge : ¬ ((dv - 2) + (l.val - 1) < dv - 2) := by omega
        rw [hnl]
        by_cases hwrap : l.val + 1 = dw - 1
        · have hnxt : (⟨((⟨(dv - 2) + (l.val - 1), by omega⟩ : Fin d').val + 1) % d',
              Nat.mod_lt _ (by omega)⟩ : Fin d') = ⟨0, by omega⟩ := by
            ext; simp only []; rw [show (dv - 2) + (l.val - 1) + 1 = d' by omega, Nat.mod_self]
          rw [hnxt]
          simp only [cfun, dif_neg hi_ge, dif_pos (show 0 < dv - 2 by omega)]
          have hl_back : (⟨(dv - 2) + (l.val - 1) - (dv - 2) + 1, by omega⟩ : Fin dw) = l := Fin.ext (by simp; omega)
          have hl_end : (⟨l.val + 1, by omega⟩ : Fin dw) = ⟨dw - 1, by omega⟩ := Fin.ext (by simp; omega)
          have hk_start : (⟨0 + 1, by omega⟩ : Fin dv) = ⟨1, by omega⟩ := rfl
          rw [hl_back, hl_end, hcw_last, hk_start, hcv_1]; simp
        · have hnxt : (⟨((⟨(dv - 2) + (l.val - 1), by omega⟩ : Fin d').val + 1) % d',
              Nat.mod_lt _ (by omega)⟩ : Fin d') = ⟨(dv - 2) + l.val, by omega⟩ := by
            ext; simp only []
            rw [show (dv - 2) + (l.val - 1) + 1 = (dv - 2) + l.val by omega,
              Nat.mod_eq_of_lt (show (dv - 2) + l.val < d' by omega)]
          rw [hnxt]
          simp only [cfun, dif_neg hi_ge, dif_neg (show ¬ ((dv - 2) + l.val < dv - 2) by omega)]
          have hl_back : (⟨(dv - 2) + (l.val - 1) - (dv - 2) + 1, by omega⟩ : Fin dw) = l := Fin.ext (by simp; omega)
          have hl_nxt : (⟨(dv - 2) + l.val - (dv - 2) + 1, by omega⟩ : Fin dw) = ⟨l.val + 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hl_back, hl_nxt]; simp
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < dv - 2
      · refine ⟨{cv ⟨i.val + 1, by omega⟩, cv (nextFin (by omega) ⟨i.val + 1, by omega⟩)},
          Or.inl ⟨⟨⟨i.val + 1, by omega⟩, rfl⟩, ?_⟩, ?_⟩
        · intro hw_in
          simp only [mem_insert, mem_singleton] at hw_in
          rcases hw_in with h1 | h1
          · exact (hcv_ne_vw _ (by simp)).2 h1.symm
          · have := cv.injective (h1.symm.trans hcv_0.symm)
            have hv := congrArg Fin.val this
            simp only [nextFin, Nat.mod_eq_of_lt (show i.val + 1 + 1 < dv by omega)] at hv; omega
        · have hnk : nextFin (show 0 < dv by omega) (⟨i.val + 1, by omega⟩ : Fin dv) = ⟨i.val + 2, by omega⟩ := by
            ext; simp [nextFin, Nat.mod_eq_of_lt (show i.val + 1 + 1 < dv by omega)]
          have hnxt : (⟨(i.val + 1) % d', Nat.mod_lt _ (by omega)⟩ : Fin d') = ⟨i.val + 1, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (show i.val + 1 < d' by omega)]
          rw [hnk, hnxt]
          simp only [cfun, dif_pos hi]
          by_cases hmid : i.val + 1 < dv - 2
          · rw [dif_pos hmid]; simp
          · rw [dif_neg hmid]
            have hk_end : (⟨i.val + 2, by omega⟩ : Fin dv) = ⟨dv - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hl_start : (⟨i.val + 1 - (dv - 2) + 1, by omega⟩ : Fin dw) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hk_end, hcv_last, hl_start, hcw_1]; simp
      · let l : Fin dw := ⟨i.val - (dv - 2) + 1, by omega⟩
        refine ⟨{cw l, cw (nextFin (by omega) l)},
          Or.inr ⟨⟨l, rfl⟩, ?_⟩, ?_⟩
        · intro hv_in
          simp only [mem_insert, mem_singleton] at hv_in
          rcases hv_in with h1 | h1
          · exact (hcw_ne_vw l (by simp [l])).1 h1.symm
          · have := cw.injective (h1.symm.trans hcw_0.symm)
            have hv := congrArg Fin.val this
            simp only [nextFin, l, Nat.mod_eq_of_lt (show i.val - (dv - 2) + 1 + 1 < dw by omega)] at hv; omega
        · have hnl : nextFin (show 0 < dw by omega) l = ⟨i.val - (dv - 2) + 2, by omega⟩ := by
            ext; simp [nextFin, l, Nat.mod_eq_of_lt (show i.val - (dv - 2) + 1 + 1 < dw by omega)]
          rw [hnl]
          by_cases hwrap : i.val + 1 = d'
          · have hnxt : (⟨(i.val + 1) % d', Nat.mod_lt _ (by omega)⟩ : Fin d') = ⟨0, by omega⟩ := by
              ext; simp [hwrap]
            rw [hnxt]
            simp only [cfun, dif_neg hi, dif_pos (show 0 < dv - 2 by omega)]
            have hl_end : (⟨i.val - (dv - 2) + 2, by omega⟩ : Fin dw) = ⟨dw - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hk_start : (⟨0 + 1, by omega⟩ : Fin dv) = ⟨1, by omega⟩ := rfl
            rw [hl_end, hcw_last, hk_start, hcv_1]; simp [l]
          · have hnxt : (⟨(i.val + 1) % d', Nat.mod_lt _ (by omega)⟩ : Fin d') = ⟨i.val + 1, by omega⟩ := by
              ext; simp [Nat.mod_eq_of_lt (show i.val + 1 < d' by omega)]
            rw [hnxt]
            simp only [cfun, dif_neg hi, dif_neg (show ¬ (i.val + 1 < dv - 2) by omega)]
            have hl_nxt : (⟨i.val + 1 - (dv - 2) + 1, by omega⟩ : Fin dw) = ⟨i.val - (dv - 2) + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hl_nxt]; simp [l]

/-- Full contraction preservation theorem: `contractFaces v₀ F` is a `SimplicialSphere m`. -/
theorem simplicialSphere_contractFaces (S : ContractibleSetup F v₀ a₀ b₀) :
    SimplicialSphere m (contractFaces v₀ F) where
  all_triangles := S.all_triangles_contractFaces
  edge_two_faces := S.edge_two_faces_contractFaces
  link_single_cycle := by
    intro u₀
    by_cases hv : u₀ = v₀
    · subst hv; exact S.link_single_cycle_v
    by_cases ha : u₀ = a₀
    · subst ha; exact S.link_single_cycle_ab S.hv_ne_a (Or.inl rfl) S.hfa
    by_cases hb : u₀ = b₀
    · subst hb; exact S.link_single_cycle_ab S.hv_ne_b (Or.inr rfl) S.hfb
    exact S.link_single_cycle_other hv ha hb
  connected := S.connected_contractFaces
  euler := S.euler_contractFaces

end Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.simplicialSphere_contractFaces
