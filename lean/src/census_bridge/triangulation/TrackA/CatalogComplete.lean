import census_bridge.triangulation.TrackA.BaseN4
import census_bridge.triangulation.TrackA.SplitInverse
import Mathlib.Tactic

/-!
# Track A Final Theorem: Completeness of the 1,249-map N=11 catalog

Combines:
- `BaseN4.simplicialSphere_four_eq_tetrahedron` (V = 4 base case)
- `SplitSetup.exists_contractible_setup` + `ContractionGlue.simplicialSphere_contractFaces`
- `SplitInverse.arcEdgeMasks_split_arcs` + `CertData.all_levels_covered` (58,888 kernel-checked splits)
- `CertData.level11_word_eq_catalog` + `Core.matches_of_relabel`

to prove `catalog_complete`: every 11-vertex combinatorial sphere triangulation `fs` satisfying
`Triangulates p fs` matches one of the 1,249 catalog maps `CatalogDegreeTable.faces t` via a
single vertex permutation `σ : Equiv.Perm (Fin 11)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset SplitCheck CertData

/-! ### 1. Bitmask correspondence for `fsLinkEdgesMask` and `splitImageMask` -/

private lemma testBit_fsLinkEdgesMask_go (v : Nat) :
    ∀ (fs : List (Nat × Nat × Nat)) (acc k : Nat),
      (fs.foldl (fun acc (a, b, c) =>
        if a == v then acc ||| pairBit b c
        else if b == v then acc ||| pairBit a c
        else if c == v then acc ||| pairBit a b
        else acc) acc).testBit k =
      (acc.testBit k || fs.any (fun (a, b, c) =>
        if a == v then pairIdx b c == k
        else if b == v then pairIdx a c == k
        else if c == v then pairIdx a b == k
        else false))
  | [], acc, k => by simp
  | (a, b, c) :: rest, acc, k => by
    simp only [List.foldl_cons, List.any_cons, testBit_fsLinkEdgesMask_go v rest]
    by_cases ha : a = v
    · simp only [ha, beq_self_eq_true, ite_true, Nat.testBit_or, testBit_pairBit]
      cases acc.testBit k <;> by_cases h : pairIdx b c = k <;> simp [h]
    · by_cases hb : b = v
      · simp only [beq_eq_false_iff_ne.mpr ha, hb, beq_self_eq_true, Bool.false_eq_true,
          ite_false, ite_true, Nat.testBit_or, testBit_pairBit]
        cases acc.testBit k <;> by_cases h : pairIdx a c = k <;> simp [h]
      · by_cases hc : c = v
        · simp only [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, hc,
            beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true,
            Nat.testBit_or, testBit_pairBit]
          cases acc.testBit k <;> by_cases h : pairIdx a b = k <;> simp [h]
        · simp only [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb,
            beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ite_false, Bool.false_or]

lemma testBit_fsLinkEdgesMask (fs : List (Nat × Nat × Nat)) (v k : Nat) :
    (fsLinkEdgesMask fs v).testBit k = true ↔
      ∃ t ∈ fs,
        (t.1 = v ∧ pairIdx t.2.1 t.2.2 = k) ∨
        (t.1 ≠ v ∧ t.2.1 = v ∧ pairIdx t.1 t.2.2 = k) ∨
        (t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 = v ∧ pairIdx t.1 t.2.1 = k) := by
  unfold fsLinkEdgesMask
  rw [testBit_fsLinkEdgesMask_go]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b, c⟩, hmem, hcond⟩
    refine ⟨(a, b, c), hmem, ?_⟩
    by_cases ha : a = v
    · simp only [ha, beq_self_eq_true, ite_true, beq_iff_eq] at hcond
      exact Or.inl ⟨ha, hcond⟩
    · by_cases hb : b = v
      · simp only [beq_eq_false_iff_ne.mpr ha, hb, beq_self_eq_true, Bool.false_eq_true,
          ite_false, ite_true, beq_iff_eq] at hcond
        exact Or.inr (Or.inl ⟨ha, hb, hcond⟩)
      · by_cases hc : c = v
        · simp only [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, hc,
            beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, beq_iff_eq] at hcond
          exact Or.inr (Or.inr ⟨ha, hb, hc, hcond⟩)
        · simp [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb,
            beq_eq_false_iff_ne.mpr hc] at hcond
  · rintro ⟨⟨a, b, c⟩, hmem, hcond⟩
    refine ⟨(a, b, c), hmem, ?_⟩
    rcases hcond with ⟨rfl, hk⟩ | ⟨ha, rfl, hk⟩ | ⟨ha, hb, rfl, hk⟩
    · simp [hk]
    · simp [beq_eq_false_iff_ne.mpr ha, hk]
    · simp [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, hk]

/-- Helper: `((mask &&& pairBit x y) != 0) = mask.testBit (pairIdx x y)`. -/
lemma band_pairBit_ne_zero (mask x y : Nat) :
    ((mask &&& pairBit x y) != 0) = mask.testBit (pairIdx x y) := by
  by_cases h : mask.testBit (pairIdx x y) = true
  · rw [h]
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have hb : (mask &&& pairBit x y).testBit (pairIdx x y) = false := by rw [h0]; simp
    rw [Nat.testBit_and, testBit_pairBit, h] at hb
    simp at hb
  · have hf : mask.testBit (pairIdx x y) = false := Bool.eq_false_iff.mpr h
    rw [hf]
    simp only [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_pairBit, Nat.zero_testBit]
    by_cases hk : pairIdx x y = k
    · subst hk; simp [hf]
    · simp [hk]

/-- Bit-level characterization of `splitImageMask`. -/
private lemma testBit_splitImageMask_fold (v newV moved permWord : Nat) :
    ∀ (fs : List (Nat × Nat × Nat)) (acc k : Nat),
      let p := fun x => permAt permWord x
      let pV := p v
      let pNew := p newV
      (fs.foldl (fun acc (x, y, z) =>
        if x == v then
          let m := (moved &&& pairBit y z) != 0
          acc ||| triBit (if m then pNew else pV) (p y) (p z)
        else if y == v then
          let m := (moved &&& pairBit x z) != 0
          acc ||| triBit (p x) (if m then pNew else pV) (p z)
        else if z == v then
          let m := (moved &&& pairBit x y) != 0
          acc ||| triBit (p x) (p y) (if m then pNew else pV)
        else
          acc ||| triBit (p x) (p y) (p z)) acc).testBit k =
      (acc.testBit k || fs.any (fun (x, y, z) =>
        if x == v then
          let m := moved.testBit (pairIdx y z)
          let (a, b, c) := sort3 (if m then pNew else pV) (p y) (p z); triIdx a b c == k
        else if y == v then
          let m := moved.testBit (pairIdx x z)
          let (a, b, c) := sort3 (p x) (if m then pNew else pV) (p z); triIdx a b c == k
        else if z == v then
          let m := moved.testBit (pairIdx x y)
          let (a, b, c) := sort3 (p x) (p y) (if m then pNew else pV); triIdx a b c == k
        else
          let (a, b, c) := sort3 (p x) (p y) (p z); triIdx a b c == k))
  | [], acc, k => by simp
  | (x, y, z) :: rest, acc, k => by
    simp only [List.foldl_cons, List.any_cons, testBit_splitImageMask_fold v newV moved permWord rest]
    by_cases hx : x = v
    · simp only [hx, beq_self_eq_true, ite_true, band_pairBit_ne_zero, Nat.testBit_or, testBit_triBit]
      rcases sort3 (if moved.testBit (pairIdx y z) = true then permAt permWord newV else permAt permWord v)
        (permAt permWord y) (permAt permWord z) with ⟨a, b, c⟩
      cases acc.testBit k <;> by_cases h : triIdx a b c = k <;> simp [h]
    · by_cases hy : y = v
      · simp only [beq_eq_false_iff_ne.mpr hx, hy, beq_self_eq_true, Bool.false_eq_true,
          ite_false, ite_true, band_pairBit_ne_zero, Nat.testBit_or, testBit_triBit]
        rcases sort3 (permAt permWord x)
          (if moved.testBit (pairIdx x z) = true then permAt permWord newV else permAt permWord v)
          (permAt permWord z) with ⟨a, b, c⟩
        cases acc.testBit k <;> by_cases h : triIdx a b c = k <;> simp [h]
      · by_cases hz : z = v
        · simp only [beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr hy, hz,
            beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, band_pairBit_ne_zero,
            Nat.testBit_or, testBit_triBit]
          rcases sort3 (permAt permWord x) (permAt permWord y)
            (if moved.testBit (pairIdx x y) = true then permAt permWord newV else permAt permWord v) with ⟨a, b, c⟩
          cases acc.testBit k <;> by_cases h : triIdx a b c = k <;> simp [h]
        · simp only [beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr hy,
            beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ite_false, Nat.testBit_or, testBit_triBit]
          rcases sort3 (permAt permWord x) (permAt permWord y) (permAt permWord z) with ⟨a, b, c⟩
          cases acc.testBit k <;> by_cases h : triIdx a b c = k <;> simp [h]

/-! ### 2. Arc-constancy on a simple cycle partitioned at `{a', b'}` -/

private lemma path_const_of_no_flip (P : Nat → Nat → Bool) :
    ∀ (eStart : Nat) (mid : List Nat) (eEnd : Nat),
      (∀ x y z, (x, y) ∈ cyclicPairs.go eEnd eStart mid →
                (y, z) ∈ cyclicPairs.go eEnd eStart mid → P x y = P y z) →
      ∃ s : Bool, ∀ p ∈ cyclicPairs.go eEnd eStart mid, P p.1 p.2 = s
  | eStart, [], eEnd, _ => ⟨P eStart eEnd, fun p hp => by
      simp only [cyclicPairs.go, List.mem_singleton] at hp; rw [hp]⟩
  | eStart, y :: ys, eEnd, hstep => by
    have hstep' : ∀ x u z, (x, u) ∈ cyclicPairs.go eEnd y ys →
        (u, z) ∈ cyclicPairs.go eEnd y ys → P x u = P u z :=
      fun x u z h1 h2 => hstep x u z (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
    obtain ⟨s, hs⟩ := path_const_of_no_flip P y ys eEnd hstep'
    refine ⟨s, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | htail
    · cases ys with
      | nil =>
        have h1 := hstep eStart y eEnd (List.mem_cons_self ..) (List.mem_cons_of_mem _ (by simp [cyclicPairs.go]))
        have h2 := hs (y, eEnd) (by simp [cyclicPairs.go])
        exact h1.trans h2
      | cons z zs =>
        have h1 := hstep eStart y z (List.mem_cons_self ..) (List.mem_cons_of_mem _ (by simp [cyclicPairs.go]))
        have h2 := hs (y, z) (by simp [cyclicPairs.go])
        exact h1.trans h2
    · exact hs p htail

/-! ### 3. Inductive step: contracted parent in catalog → `F` in catalog -/

set_option maxHeartbeats 4000000 in
/-- If `S : ContractibleSetup F v₀ a₀ b₀` (`4 ≤ m ≤ 10`) has its contracted triangulation
equal to `decodeTriang m (mapWord m pid)`, then `F` is isomorphic to some catalog map at `m + 1`. -/
theorem step_catalog_covered {m : ℕ} (hm4 : 4 ≤ m) (hm10 : m ≤ 10)
    {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}
    (S : ContractibleSetup F v₀ a₀ b₀)
    {pid : Nat} (hpid : pid < mapCount m)
    (hEq : contractFaces v₀ F = decodeTriang m (mapWord m pid)) :
    ∃ cid < mapCount (m + 1), Isomorphic (decodeTriang (m + 1) (mapWord (m + 1) cid)) F := by
  classical
  let fsP := decodeFaces (2 * m - 4) (mapWord m pid)
  let cyc := linkCycle m fsP v₀.val
  let verts := linkVertsList m fsP v₀.val
  have hvalP : checkFacesValid m fsP = true := all_maps_valid m hm4 (by omega) pid hpid
  have hlnkP : checkParentLink m fsP v₀.val = true := all_parent_links_valid m hm4 hm10 pid hpid v₀.val v₀.isLt
  simp only [checkParentLink, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hlnkP
  obtain ⟨⟨⟨⟨⟨hcyc_len3, hcyc_nodup⟩, hcyc_vlen⟩, hverts_sorted⟩, hcyc_all⟩, hcyc_mask⟩ := hlnkP
  have hvalP' := hvalP
  simp only [checkFacesValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvalP'
  -- Helper: link-vertex membership in `verts` ↔ edge with `v₀` in `contractFaces v₀ F`.
  have mem_verts_of_edge : ∀ u₀ : Fin m, ({v₀, u₀} : Finset (Fin m)) ∈ edges (contractFaces v₀ F) →
      u₀.val ∈ verts := by
    intro u₀ he
    have huv : u₀ ≠ v₀ := by
      have hc2 := card_of_mem_edges he; intro h; subst h; simp at hc2
    rw [hEq] at he
    obtain ⟨f, hf, hsub, _⟩ := mem_edges_iff.mp he
    obtain ⟨⟨x, y, z⟩, ht, hx, hy, hz, rfl⟩ := (mem_listToTriang_iff hvalP f).mp hf
    have hv_in : v₀ ∈ ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset (Fin m)) := hsub (by simp)
    have hu_in : u₀ ∈ ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset (Fin m)) := hsub (by simp)
    simp only [verts, linkVertsList, List.mem_filter, List.mem_range, Bool.and_eq_true,
      bne_iff_ne, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨u₀.isLt, fun h => huv (Fin.ext h), (x, y, z), ht, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hv_in
      rcases hv_in with h1 | h2 | h3
      · left; left; exact (congrArg Fin.val h1).symm
      · left; right; exact (congrArg Fin.val h2).symm
      · right; exact (congrArg Fin.val h3).symm
    · simp only [mem_insert, mem_singleton] at hu_in
      rcases hu_in with h1 | h2 | h3
      · left; left; exact (congrArg Fin.val h1).symm
      · left; right; exact (congrArg Fin.val h2).symm
      · right; exact (congrArg Fin.val h3).symm
  -- Show `a₀.val ∈ verts`, `b₀.val ∈ verts`, and `cyc` has the same elements as `verts`.
  have hva_e : ({v₀, a₀} : Finset (Fin m)) ∈ edges (contractFaces v₀ F) := by
    rw [S.edges_contractFaces]
    refine Finset.mem_image.mpr ⟨{v₀.castSucc, a₀.castSucc},
      Finset.mem_erase.mpr ⟨fun heq => by
        have hm : Fin.last m ∈ ({v₀.castSucc, a₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h'
        · exact Fin.castSucc_ne_last v₀ h'.symm
        · exact Fin.castSucc_ne_last a₀ h'.symm, S.va_mem_edges⟩, by simp⟩
  have hvb_e : ({v₀, b₀} : Finset (Fin m)) ∈ edges (contractFaces v₀ F) := by
    rw [S.edges_contractFaces]
    refine Finset.mem_image.mpr ⟨{v₀.castSucc, b₀.castSucc},
      Finset.mem_erase.mpr ⟨fun heq => by
        have hm : Fin.last m ∈ ({v₀.castSucc, b₀.castSucc} : Finset (Fin (m + 1))) := by rw [heq]; simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h' | h'
        · exact Fin.castSucc_ne_last v₀ h'.symm
        · exact Fin.castSucc_ne_last b₀ h'.symm, S.vb_mem_edges⟩, by simp⟩
  have ha_verts : a₀.val ∈ verts := mem_verts_of_edge a₀ hva_e
  have hb_verts : b₀.val ∈ verts := mem_verts_of_edge b₀ hvb_e
  have hverts_nodup : verts.Nodup := by
    dsimp [verts, linkVertsList]
    exact List.Nodup.filter _ List.nodup_range
  have hcyc_mem_iff : ∀ u, u ∈ cyc ↔ u ∈ verts := by
    have hsub : cyc.toFinset ⊆ verts.toFinset := by
      intro u hu
      have hu' := List.mem_toFinset.mp hu
      have hall := hcyc_all u hu'
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hall
      exact List.mem_toFinset.mpr hall.2
    have hcard : cyc.toFinset.card = verts.toFinset.card := by
      rw [List.toFinset_card_of_nodup hcyc_nodup, List.toFinset_card_of_nodup hverts_nodup, hcyc_vlen]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
  -- Define `a' = min a₀.val b₀.val` and `b' = max a₀.val b₀.val`.
  let a' := min a₀.val b₀.val
  let b' := max a₀.val b₀.val
  have hab_lt : a' < b' := by
    have hne : a₀.val ≠ b₀.val := fun h => S.ha_ne_b (Fin.ext h)
    omega
  have ha'_verts : a' ∈ verts := by
    dsimp [a']; rcases le_total a₀.val b₀.val with h | h
    · rw [min_eq_left h]; exact ha_verts
    · rw [min_eq_right h]; exact hb_verts
  have hb'_verts : b' ∈ verts := by
    dsimp [b']; rcases le_total a₀.val b₀.val with h | h
    · rw [max_eq_right h]; exact hb_verts
    · rw [max_eq_left h]; exact ha_verts
  have hab_pairs : (a', b') ∈ orderedPairs verts :=
    mem_orderedPairs_of_strictSorted verts hverts_sorted a' b' ha'_verts hb'_verts hab_lt
  -- Rotate `cyc` to `a'`, and split at `b'`.
  have ha'_cyc : a' ∈ cyc := (hcyc_mem_iff a').mpr ha'_verts
  have hb'_cyc : b' ∈ cyc := (hcyc_mem_iff b').mpr hb'_verts
  obtain ⟨pre, suf, hcyc_split, hrot_eq⟩ := rotateTo_spec ha'_cyc
  have hrot_nodup : (a' :: (suf ++ pre)).Nodup := by
    have h1 : (pre ++ a' :: suf).Nodup := hcyc_split ▸ hcyc_nodup
    rw [List.nodup_append] at h1
    rw [List.nodup_cons, List.nodup_append]
    obtain ⟨hpre, ha_suf, hdisj⟩ := h1
    rw [List.nodup_cons] at ha_suf
    refine ⟨?_, ha_suf.2, hpre, fun x hx1 y hy2 => (hdisj y hy2 x (List.mem_cons_of_mem _ hx1)).symm⟩
    intro hmem
    rcases List.mem_append.mp hmem with hs | hp
    · exact ha_suf.1 hs
    · exact hdisj a' hp a' (List.mem_cons_self ..) rfl
  have hb'_in_tail : b' ∈ suf ++ pre := by
    have h1 : b' ∈ pre ++ a' :: suf := hcyc_split ▸ hb'_cyc
    rcases List.mem_append.mp h1 with hp | hs
    · exact List.mem_append_right _ hp
    · rcases List.mem_cons.mp hs with hba | hs'
      · omega
      · exact List.mem_append_left _ hs'
  obtain ⟨mid1, mid2, htail_eq⟩ := List.append_of_mem hb'_in_tail
  have hrot_mid : rotateTo a' cyc = a' :: (mid1 ++ b' :: mid2) := by
    rw [hrot_eq, htail_eq]
  have hrot_mid_nodup : (a' :: (mid1 ++ b' :: mid2)).Nodup := htail_eq ▸ hrot_nodup
  have hb'_not_mid1 : b' ∉ mid1 := by
    rw [List.nodup_cons, List.nodup_append] at hrot_mid_nodup
    exact fun hm => hrot_mid_nodup.2.2.2 b' hm b' (List.mem_cons_self ..) rfl
  -- Helper: every pair `(x, y) ∈ cyclicPairs (rotateTo a' cyc)` is a link edge of `v₀` in `contractFaces v₀ F`,
  -- so either `{v₀.castSucc, x, y} ∈ F` or `{Fin.last m, x, y} ∈ F` (exclusively!).
  let inW : Nat → Nat → Bool := fun x y =>
    decide (∃ (hx : x < m) (hy : y < m),
      ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F)
  let inV : Nat → Nat → Bool := fun x y =>
    decide (∃ (hx : x < m) (hy : y < m),
      ({v₀.castSucc, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F)
  have hpair_lift : ∀ x y, (x, y) ∈ cyclicPairs (rotateTo a' cyc) →
      ∃ (hx : x < m) (hy : y < m), x ≠ y ∧ x ≠ v₀.val ∧ y ≠ v₀.val ∧
        (({v₀.castSucc, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∨
         ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) ∧
        ¬ (({v₀.castSucc, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∧
           ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) := by
    intro x y hxy
    have hxy_cyc : (x, y) ∈ cyclicPairs cyc := (mem_cyclicPairs_rotateTo ha'_cyc _).mp hxy
    have hbit : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx x y) = true := by
      rw [← hcyc_mask, testBit_cycleEdgesMask]
      exact ⟨(x, y), hxy_cyc, rfl⟩
    obtain ⟨⟨t1, t2, t3⟩, ht, hcond⟩ := (testBit_fsLinkEdgesMask fsP v₀.val (pairIdx x y)).mp hbit
    have ht_ord := hvalP'.1 (t1, t2, t3) ht
    simp only at ht_ord
    have ht1 : t1 < m := by omega
    have ht2 : t2 < m := by omega
    have ht3 : t3 < m := by omega
    have hface_P : ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) ∈ contractFaces v₀ F := by
      rw [hEq]
      exact (mem_listToTriang_iff hvalP _).mpr ⟨(t1, t2, t3), ht, ht1, ht2, ht3, rfl⟩
    -- Extract the two non-`v₀` vertices `p, q` from `(t1, t2, t3)` with `pairIdx p q = pairIdx x y`.
    have hpair_mem : ∀ (p q : Nat) (hp : p < m) (hq : q < m), p ≠ q → p ≠ v₀.val → q ≠ v₀.val →
        pairIdx p q = pairIdx x y →
        ({v₀, ⟨p, hp⟩, ⟨q, hq⟩} : Finset (Fin m)) ∈ contractFaces v₀ F →
        ∃ (hx : x < m) (hy : y < m), x ≠ y ∧ x ≠ v₀.val ∧ y ≠ v₀.val ∧
          (({v₀.castSucc, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∨
           ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) ∧
          ¬ (({v₀.castSucc, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∧
             ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨y, hy⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) := by
      intro p q hp hq hpq hpv hqv hidx hfin
      have hxy_ne : x ≠ y := by
        -- Both `x` and `y` appear consecutively in `Nodup` cycle `rotateTo a' cyc` of length ≥ 3
        have hstep_ne : ∀ (h prev : Nat) (l : List Nat), (h :: l).Nodup →
            (prev = h → l ≠ []) → (∀ z ∈ l, prev ≠ z) →
            ∀ u w, (u, w) ∈ cyclicPairs.go h prev l → u ≠ w := by
          intro h prev l hnd hne hdisj
          induction l generalizing prev with
          | nil =>
            intro u w hm; simp only [cyclicPairs.go, List.mem_singleton] at hm
            rcases hm with ⟨rfl, rfl⟩
            exact fun heq => hne heq rfl
          | cons z zs ih =>
            intro u w hm
            rcases List.mem_cons.mp hm with ⟨rfl, rfl⟩ | htail
            · exact hdisj z (List.mem_cons_self ..)
            · have hnd' := List.nodup_cons.mp hnd
              have hndz := List.nodup_cons.mp hnd'.2
              exact ih z (List.nodup_cons.mpr ⟨fun hm' => hnd'.1 (List.mem_cons_of_mem _ hm'), hndz.2⟩)
                (fun heq _ => hnd'.1 (heq ▸ List.mem_cons_self ..))
                (fun w' hw' => fun heq => hndz.1 (heq ▸ hw')) u w htail
        have hrot_len : 3 ≤ (rotateTo a' cyc).length := by
          rw [hrot_eq]
          have hcl : (pre ++ a' :: suf).length = cyc.length := congrArg List.length hcyc_split.symm
          change 3 ≤ cyc.length at hcyc_len3
          simp only [List.length_cons, List.length_append] at hcl ⊢; omega
        rw [hrot_mid] at hxy hrot_len
        have hnd := List.nodup_cons.mp hrot_mid_nodup
        exact hstep_ne a' a' (mid1 ++ b' :: mid2) hrot_mid_nodup
          (fun _ hnil => by simp [hnil] at hrot_len)
          (fun z hz => fun heq => hnd.1 (heq ▸ hz)) x y hxy
      have hpeq := (pairIdx_eq_iff hpq hxy_ne).mp hidx
      have h_for_pq :
          (({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∨
           ({Fin.last m, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) ∧
          ¬ (({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F ∧
             ({Fin.last m, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F) := by
        constructor
        · obtain ⟨f₀, hf₀, hf₀_img⟩ := Finset.mem_image.mp hfin
          simp only [mem_filter] at hf₀
          have hp_in : (⟨p, hp⟩ : Fin m).castSucc ∈ f₀ := by
            have hm : (⟨p, hp⟩ : Fin m) ∈ f₀.image (contractMap v₀) := by rw [hf₀_img]; simp
            obtain ⟨u, huf, hup⟩ := Finset.mem_image.mp hm
            cases u using Fin.lastCases with
            | last => rw [contractMap_last] at hup; exact (hpv (congrArg Fin.val hup).symm).elim
            | cast u' => rw [contractMap_castSucc] at hup; subst hup; exact huf
          have hq_in : (⟨q, hq⟩ : Fin m).castSucc ∈ f₀ := by
            have hm : (⟨q, hq⟩ : Fin m) ∈ f₀.image (contractMap v₀) := by rw [hf₀_img]; simp
            obtain ⟨u, huf, huq⟩ := Finset.mem_image.mp hm
            cases u using Fin.lastCases with
            | last => rw [contractMap_last] at huq; exact (hqv (congrArg Fin.val huq).symm).elim
            | cast u' => rw [contractMap_castSucc] at huq; subst huq; exact huf
          have hvw_in : v₀.castSucc ∈ f₀ ∨ Fin.last m ∈ f₀ := by
            have hm : v₀ ∈ f₀.image (contractMap v₀) := by rw [hf₀_img]; simp
            obtain ⟨u, huf, huv⟩ := Finset.mem_image.mp hm
            cases u using Fin.lastCases with
            | last => exact Or.inr huf
            | cast u' => rw [contractMap_castSucc] at huv; subst huv; exact Or.inl huf
          rcases hvw_in with hv_in | hw_in
          · left
            have hsub : ({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ⊆ f₀ := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            have hc3 : ({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hpv.symm, hqv.symm]),
                Finset.card_pair (by simp [Fin.ext_iff, hpq])]
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles f₀ hf₀.1, hc3])
            exact heq ▸ hf₀.1
          · right
            have hsub : ({Fin.last m, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ⊆ f₀ := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            have hc3 : ({Fin.last m, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
                Finset.card_pair (by simp [Fin.ext_iff, hpq])]
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles f₀ hf₀.1, hc3])
            exact heq ▸ hf₀.1
        · rintro ⟨hfv, hfw⟩
          have h1 : ({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈
              ContractibleSetup.remFaces v₀ F := by
            refine Finset.mem_filter.mpr ⟨hfv, fun ⟨_, hw⟩ => ?_⟩
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with h' | h' | h'
            · exact Fin.castSucc_ne_last v₀ h'.symm
            · exact Fin.castSucc_ne_last ⟨p, hp⟩ h'.symm
            · exact Fin.castSucc_ne_last ⟨q, hq⟩ h'.symm
          have h2 : ({Fin.last m, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈
              ContractibleSetup.remFaces v₀ F := by
            refine Finset.mem_filter.mpr ⟨hfw, fun ⟨hv, _⟩ => ?_⟩
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with h' | h' | h'
            · exact Fin.castSucc_ne_last v₀ h'
            · exact hpv (congrArg Fin.val (Fin.castSucc_inj.mp h'.symm))
            · exact hqv (congrArg Fin.val (Fin.castSucc_inj.mp h'.symm))
          have hsame := S.image_injOn_remFaces h1 h2 (by simp)
          have hw_in : Fin.last m ∈ ({v₀.castSucc, (⟨p, hp⟩ : Fin m).castSucc, (⟨q, hq⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) := by
            rw [hsame]; simp
          simp only [mem_insert, mem_singleton] at hw_in
          rcases hw_in with h' | h' | h'
          · exact Fin.castSucc_ne_last v₀ h'.symm
          · exact Fin.castSucc_ne_last ⟨p, hp⟩ h'.symm
          · exact Fin.castSucc_ne_last ⟨q, hq⟩ h'.symm
      rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp, hq, hpq, hpv, hqv, h_for_pq⟩
      · refine ⟨hq, hp, hpq.symm, hqv, hpv, ?_⟩
        simpa [Finset.pair_comm] using h_for_pq
    simp only at hcond
    rcases hcond with ⟨hv1, hidx⟩ | ⟨_, hv2, hidx⟩ | ⟨_, _, hv3, hidx⟩
    · exact hpair_mem t2 t3 ht2 ht3 (by omega) (by omega) (by omega) hidx
        (by convert hface_P using 1; congr 1; exact Fin.ext hv1.symm)
    · exact hpair_mem t1 t3 ht1 ht3 (by omega) (by omega) (by omega) hidx
        (by convert hface_P using 1; rw [show (⟨t2, ht2⟩ : Fin m) = v₀ from Fin.ext hv2]; ext u; simp; tauto)
    · exact hpair_mem t1 t2 ht1 ht2 (by omega) (by omega) (by omega) hidx
        (by convert hface_P using 1; rw [show (⟨t3, ht3⟩ : Fin m) = v₀ from Fin.ext hv3]; ext u; simp; tauto)
  -- No flip at any vertex `u ≠ a', b'`: `inW` is constant on `fwdList` and constant on `bwdList`!
  have hno_flip : ∀ x u z,
      (x, u) ∈ cyclicPairs (rotateTo a' cyc) →
      (u, z) ∈ cyclicPairs (rotateTo a' cyc) →
      u ≠ a' → u ≠ b' → inW x u = inW u z := by
    intro x u z hxu huz hua hub
    obtain ⟨hx, hu, hxu_ne, hxv, huv, hxu_or, hxu_not⟩ := hpair_lift x u hxu
    obtain ⟨_, hz, huz_ne, _, hzv, huz_or, huz_not⟩ := hpair_lift u z huz
    have hu_not_ab : (⟨u, hu⟩ : Fin m).castSucc ≠ a₀.castSucc ∧ (⟨u, hu⟩ : Fin m).castSucc ≠ b₀.castSucc := by
      constructor <;> intro h' <;> have hv := congrArg Fin.val (Fin.castSucc_inj.mp h') <;> simp at hv <;> omega
    have hinW_xu : inW x u = true ↔ ({Fin.last m, (⟨x, hx⟩ : Fin m).castSucc, (⟨u, hu⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
      simp [inW, hx, hu]
    have hinW_uz : inW u z = true ↔ ({Fin.last m, (⟨u, hu⟩ : Fin m).castSucc, (⟨z, hz⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
      simp [inW, hu, hz]
    apply Bool.eq_iff_iff.mpr
    rw [hinW_xu, hinW_uz]
    constructor
    · intro hw1
      rcases huz_or with hv2 | hw2
      · exfalso
        have h1 : (⟨u, hu⟩ : Fin m).castSucc ∈ linkVerts F v₀.castSucc := by
          simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
          exact ⟨_, ⟨hv2, by simp⟩, by simp [Fin.ext_iff, huv], by simp⟩
        have h2 : (⟨u, hu⟩ : Fin m).castSucc ∈ linkVerts F (Fin.last m) := by
          simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
          exact ⟨_, ⟨hw1, by simp⟩, Fin.castSucc_ne_last _, by simp⟩
        rcases S.hcommon _ h1 h2 with ha' | hb'
        · exact hu_not_ab.1 ha'
        · exact hu_not_ab.2 hb'
      · exact hw2
    · intro hw2
      rcases hxu_or with hv1 | hw1
      · exfalso
        have h1 : (⟨u, hu⟩ : Fin m).castSucc ∈ linkVerts F v₀.castSucc := by
          simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
          exact ⟨_, ⟨hv1, by simp⟩, by simp [Fin.ext_iff, huv], by simp⟩
        have h2 : (⟨u, hu⟩ : Fin m).castSucc ∈ linkVerts F (Fin.last m) := by
          simp only [linkVerts, mem_biUnion, mem_filter, mem_erase]
          exact ⟨_, ⟨hw2, by simp⟩, Fin.castSucc_ne_last _, by simp⟩
        rcases S.hcommon _ h1 h2 with ha' | hb'
        · exact hu_not_ab.1 ha'
        · exact hu_not_ab.2 hb'
      · exact hw1
  -- Both `fwdList := cyclicPairs.go b' a' mid1` and `bwdList := cyclicPairs.go a' b' mid2` are subsets of `cyclicPairs (rotateTo a' cyc)`.
  let fwdList := cyclicPairs.go b' a' mid1
  let bwdList := cyclicPairs.go a' b' mid2
  have hrot_pairs_iff : ∀ p, p ∈ cyclicPairs (rotateTo a' cyc) ↔ p ∈ fwdList ∨ p ∈ bwdList := by
    rw [hrot_mid]
    have hsplit : ∀ (prev : Nat) (l : List Nat),
        ∀ q, q ∈ cyclicPairs.go a' prev (l ++ b' :: mid2) ↔
          q ∈ cyclicPairs.go b' prev l ∨ q ∈ bwdList := by
      intro prev l
      induction l generalizing prev with
      | nil => intro q; simp [cyclicPairs.go, bwdList]
      | cons y ys ih =>
        intro q
        simp only [List.cons_append, cyclicPairs.go, List.mem_cons]
        rw [ih y q]; tauto
    exact hsplit a' mid1
  -- All intermediate vertices in `fwdList` are in `mid1` (≠ `a'`, `b'`); all in `bwdList` are in `mid2` (≠ `a'`, `b'`).
  have hmid_ne : ∀ u ∈ mid1, u ≠ a' ∧ u ≠ b' := by
    intro u hu
    have hnd := List.nodup_cons.mp hrot_mid_nodup
    exact ⟨fun h => hnd.1 (List.mem_append_left _ (h ▸ hu)), fun h => hb'_not_mid1 (h ▸ hu)⟩
  have hmid2_ne : ∀ u ∈ mid2, u ≠ a' ∧ u ≠ b' := by
    intro u hu
    have hnd := List.nodup_cons.mp hrot_mid_nodup
    have hnd2 := (List.nodup_append.mp hnd.2).2.1
    have hndb := List.nodup_cons.mp hnd2
    exact ⟨fun h => hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (h ▸ hu))),
      fun h => hndb.1 (h ▸ hu)⟩
  have hgo_snd_mem : ∀ (eEnd eStart : Nat) (l : List Nat) (x y : Nat),
      (x, y) ∈ cyclicPairs.go eEnd eStart l → y ∈ l ∨ y = eEnd := by
    intro eEnd eStart l
    induction l generalizing eStart with
    | nil =>
      intro x y hm; simp only [cyclicPairs.go, List.mem_singleton] at hm
      rcases Prod.mk.inj hm with ⟨rfl, rfl⟩; exact Or.inr rfl
    | cons z zs ih =>
      intro x y hm
      rcases List.mem_cons.mp hm with ⟨_, rfl⟩ | htail
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih z x y htail with hl | he
        · exact Or.inl (List.mem_cons_of_mem _ hl)
        · exact Or.inr he
  have hgo_fst_mem : ∀ (eEnd eStart : Nat) (l : List Nat) (x y : Nat),
      (x, y) ∈ cyclicPairs.go eEnd eStart l → x ∈ l ∨ x = eStart := by
    intro eEnd eStart l
    induction l generalizing eStart with
    | nil =>
      intro x y hm; simp only [cyclicPairs.go, List.mem_singleton] at hm
      rcases Prod.mk.inj hm with ⟨rfl, rfl⟩; exact Or.inr rfl
    | cons z zs ih =>
      intro x y hm
      rcases List.mem_cons.mp hm with ⟨rfl, _⟩ | htail
      · exact Or.inr rfl
      · rcases ih z x y htail with hl | he
        · exact Or.inl (List.mem_cons_of_mem _ hl)
        · exact Or.inl (he ▸ List.mem_cons_self ..)
  have hconst_fwd : ∃ s₀ : Bool, ∀ p ∈ fwdList, inW p.1 p.2 = s₀ := by
    apply path_const_of_no_flip inW a' mid1 b'
    intro x u z h1 h2
    have hu_in_mid1 : u ∈ mid1 := by
      rcases hgo_snd_mem b' a' mid1 x u h1 with hm | rfl
      · exact hm
      · rcases hgo_fst_mem b' a' mid1 b' z h2 with hm2 | hba
        · exact (hb'_not_mid1 hm2).elim
        · omega
    exact hno_flip x u z ((hrot_pairs_iff _).mpr (Or.inl h1)) ((hrot_pairs_iff _).mpr (Or.inl h2))
      (hmid_ne u hu_in_mid1).1 (hmid_ne u hu_in_mid1).2
  have hconst_bwd : ∃ s₁ : Bool, ∀ p ∈ bwdList, inW p.1 p.2 = s₁ := by
    apply path_const_of_no_flip inW b' mid2 a'
    intro x u z h1 h2
    have hu_in_mid2 : u ∈ mid2 := by
      rcases hgo_snd_mem a' b' mid2 x u h1 with hm | rfl
      · exact hm
      · rcases hgo_fst_mem a' b' mid2 a' z h2 with hm2 | hab
        · exfalso; exact (hmid2_ne a' hm2).1 rfl
        · omega
    exact hno_flip x u z ((hrot_pairs_iff _).mpr (Or.inr h1)) ((hrot_pairs_iff _).mpr (Or.inr h2))
      (hmid2_ne u hu_in_mid2).1 (hmid2_ne u hu_in_mid2).2
  obtain ⟨s₀, hs₀⟩ := hconst_fwd
  obtain ⟨s₁, hs₁⟩ := hconst_bwd
  -- Show `s₀ ≠ s₁`: both `v₀.castSucc` and `Fin.last m` have faces in `remFaces v₀ F`!
  have hex_W : ∃ p ∈ cyclicPairs (rotateTo a' cyc), inW p.1 p.2 = true := by
    obtain ⟨dw, hdw, cw, hcw, hlw⟩ := S.hSphere.link_single_cycle (Fin.last m)
    -- `cw` has length `dw ≥ 3`, so at least one face `{Fin.last m, x, y}` avoids `v₀.castSucc`!
    have hnot_all_v : ∃ i : Fin dw, v₀.castSucc ∉ ({cw i, cw (nextFin (by omega) i)} : Finset (Fin (m + 1))) := by
      by_cases h0 : cw ⟨0, by omega⟩ = v₀.castSucc
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with h1 | h2
        · have := cw.injective (h1.symm.trans h0.symm); simp at this
        · have := cw.injective (h2.symm.trans h0.symm)
          have hv := congrArg Fin.val this
          simp only [nextFin, Nat.mod_eq_of_lt (show 2 < dw by omega)] at hv; omega
      · by_cases h1 : cw ⟨1, by omega⟩ = v₀.castSucc
        · refine ⟨⟨2, by omega⟩, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with h2 | h3
          · have := cw.injective (h2.symm.trans h1.symm); simp at this
          · have := cw.injective (h3.symm.trans h1.symm)
            have hv := congrArg Fin.val this
            simp only [nextFin] at hv
            by_cases hdw3 : dw = 3
            · rw [hdw3] at hv; simp at hv
            · rw [Nat.mod_eq_of_lt (show 3 < dw by omega)] at hv; omega
        · refine ⟨⟨0, by omega⟩, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with h' | h'
          · exact h0 h'.symm
          · have hn : nextFin (show 0 < dw by omega) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
              ext; simp [nextFin, Nat.mod_eq_of_lt (show 1 < dw by omega)]
            rw [hn] at h'; exact h1 h'.symm
    obtain ⟨i, hi_notv⟩ := hnot_all_v
    let x := cw i
    let y := cw (nextFin (by omega) i)
    have hx_ne_w : x ≠ Fin.last m := hcw i
    have hy_ne_w : y ≠ Fin.last m := hcw (nextFin (by omega) i)
    have hfx : ({Fin.last m, x, y} : Finset (Fin (m + 1))) ∈ F := linkFace_mem hdw hlw i
    cases hx' : x using Fin.lastCases with
    | last => exact (hx_ne_w hx').elim
    | cast x₀ =>
      cases hy' : y using Fin.lastCases with
      | last => exact (hy_ne_w hy').elim
      | cast y₀ =>
        have hfx' : ({Fin.last m, x₀.castSucc, y₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
          simpa [hx', hy'] using hfx
        have hf_img : ({v₀, x₀, y₀} : Finset (Fin m)) ∈ decodeTriang m (mapWord m pid) := by
          rw [← hEq]
          refine Finset.mem_image.mpr ⟨{Fin.last m, x₀.castSucc, y₀.castSucc},
            Finset.mem_filter.mpr ⟨hfx', fun ⟨hv, _⟩ => ?_⟩, by simp⟩
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with h' | h' | h'
          · exact Fin.castSucc_ne_last v₀ h'
          · exact hi_notv (by simp [x, hx', h'])
          · exact hi_notv (by simp [y, hy', h'])
        obtain ⟨⟨t1, t2, t3⟩, ht, ht1, ht2, ht3, hf_eq⟩ := (mem_listToTriang_iff hvalP _).mp hf_img
        have hbit : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx x₀.val y₀.val) = true := by
          rw [testBit_fsLinkEdgesMask]
          refine ⟨(t1, t2, t3), ht, ?_⟩
          have ht_ord := hvalP'.1 (t1, t2, t3) ht; simp only at ht_ord
          have hv_in : v₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hx_in : x₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hy_in : y₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hxy_ne : x₀ ≠ y₀ := by
            intro h'; have := cw.injective (hx'.trans (by rw [h', ← hy']))
            have hv := congrArg Fin.val this; simp only [nextFin] at hv
            by_cases hl : i.val + 1 = dw
            · rw [hl, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hxv_ne : x₀ ≠ v₀ := fun h => hi_notv (by simp [x, hx', h])
          have hyv_ne : y₀ ≠ v₀ := fun h => hi_notv (by simp [y, hy', h])
          simp only [mem_insert, mem_singleton] at hv_in hx_in hy_in
          rcases hv_in with hv1 | hv2 | hv3
          · left; refine ⟨(congrArg Fin.val hv1).symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h1.trans hv1.symm))
            all_goals try (exfalso; exact hyv_ne (h1'.trans hv1.symm))
            all_goals try (exfalso; exact hxy_ne (h2.trans h2'.symm))
            all_goals try (exfalso; exact hxy_ne (h3.trans h3'.symm))
            · rw [congrArg Fin.val h2, congrArg Fin.val h3']
            · rw [congrArg Fin.val h3, congrArg Fin.val h2', pairIdx_comm]
          · right; left
            have hv2' : v₀.val = t2 := congrArg Fin.val hv2
            dsimp only
            refine ⟨by omega, hv2'.symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h2.trans hv2.symm))
            all_goals try (exfalso; exact hyv_ne (h2'.trans hv2.symm))
            all_goals try (exfalso; exact hxy_ne (h1.trans h1'.symm))
            all_goals try (exfalso; exact hxy_ne (h3.trans h3'.symm))
            · rw [congrArg Fin.val h1, congrArg Fin.val h3']
            · rw [congrArg Fin.val h3, congrArg Fin.val h1', pairIdx_comm]
          · right; right
            have hv3' : v₀.val = t3 := congrArg Fin.val hv3
            dsimp only
            refine ⟨by omega, by omega, hv3'.symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h3.trans hv3.symm))
            all_goals try (exfalso; exact hyv_ne (h3'.trans hv3.symm))
            all_goals try (exfalso; exact hxy_ne (h1.trans h1'.symm))
            all_goals try (exfalso; exact hxy_ne (h2.trans h2'.symm))
            · rw [congrArg Fin.val h1, congrArg Fin.val h2']
            · rw [congrArg Fin.val h2, congrArg Fin.val h1', pairIdx_comm]
        rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit
        obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit
        have hp_rot : (p1, p2) ∈ cyclicPairs (rotateTo a' cyc) := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
        obtain ⟨hp1, hp2, hp12, _, _, _, _⟩ := hpair_lift p1 p2 hp_rot
        have hxy_ne_val : x₀.val ≠ y₀.val := by
          intro h'; have h'' : x₀ = y₀ := Fin.ext h'
          have := cw.injective (hx'.trans (by rw [h'', ← hy']))
          have hv := congrArg Fin.val this; simp only [nextFin] at hv
          by_cases hl : i.val + 1 = dw
          · rw [hl, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        refine ⟨(p1, p2), hp_rot, ?_⟩
        simp only [inW, decide_eq_true_eq]
        rcases (pairIdx_eq_iff hp12 hxy_ne_val).mp hp_idx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨hp1, hp2, ?_⟩
          have e1 : (⟨p1, hp1⟩ : Fin m) = x₀ := Fin.ext h1
          have e2 : (⟨p2, hp2⟩ : Fin m) = y₀ := Fin.ext h2
          rwa [e1, e2]
        · refine ⟨hp1, hp2, ?_⟩
          have e1 : (⟨p1, hp1⟩ : Fin m) = y₀ := Fin.ext h1
          have e2 : (⟨p2, hp2⟩ : Fin m) = x₀ := Fin.ext h2
          rw [e1, e2]; convert hfx' using 1; ext u; simp; tauto
  have hex_V : ∃ p ∈ cyclicPairs (rotateTo a' cyc), inW p.1 p.2 = false := by
    obtain ⟨dv, hdv, cv, hcv, hlv⟩ := S.hSphere.link_single_cycle v₀.castSucc
    have hnot_all_w : ∃ i : Fin dv, Fin.last m ∉ ({cv i, cv (nextFin (by omega) i)} : Finset (Fin (m + 1))) := by
      by_cases h0 : cv ⟨0, by omega⟩ = Fin.last m
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with h1 | h2
        · have := cv.injective (h1.symm.trans h0.symm); simp at this
        · have := cv.injective (h2.symm.trans h0.symm)
          have hv := congrArg Fin.val this
          simp only [nextFin, Nat.mod_eq_of_lt (show 2 < dv by omega)] at hv; omega
      · by_cases h1 : cv ⟨1, by omega⟩ = Fin.last m
        · refine ⟨⟨2, by omega⟩, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with h2 | h3
          · have := cv.injective (h2.symm.trans h1.symm); simp at this
          · have := cv.injective (h3.symm.trans h1.symm)
            have hv := congrArg Fin.val this
            simp only [nextFin] at hv
            by_cases hdv3 : dv = 3
            · rw [hdv3] at hv; simp at hv
            · rw [Nat.mod_eq_of_lt (show 3 < dv by omega)] at hv; omega
        · refine ⟨⟨0, by omega⟩, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with h' | h'
          · exact h0 h'.symm
          · have hn : nextFin (show 0 < dv by omega) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
              ext; simp [nextFin, Nat.mod_eq_of_lt (show 1 < dv by omega)]
            rw [hn] at h'; exact h1 h'.symm
    obtain ⟨i, hi_notw⟩ := hnot_all_w
    let x := cv i
    let y := cv (nextFin (by omega) i)
    have hx_ne_w : x ≠ Fin.last m := fun h => hi_notw (by simp [x, h])
    have hy_ne_w : y ≠ Fin.last m := fun h => hi_notw (by simp [y, h])
    have hfx : ({v₀.castSucc, x, y} : Finset (Fin (m + 1))) ∈ F := linkFace_mem hdv hlv i
    cases hx' : x using Fin.lastCases with
    | last => exact (hx_ne_w hx').elim
    | cast x₀ =>
      cases hy' : y using Fin.lastCases with
      | last => exact (hy_ne_w hy').elim
      | cast y₀ =>
        have hfx' : ({v₀.castSucc, x₀.castSucc, y₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
          simpa [hx', hy'] using hfx
        have hf_img : ({v₀, x₀, y₀} : Finset (Fin m)) ∈ decodeTriang m (mapWord m pid) := by
          rw [← hEq]
          refine Finset.mem_image.mpr ⟨{v₀.castSucc, x₀.castSucc, y₀.castSucc},
            Finset.mem_filter.mpr ⟨hfx', fun ⟨_, hw⟩ => ?_⟩, by simp⟩
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h' | h' | h'
          · exact Fin.castSucc_ne_last v₀ h'.symm
          · exact Fin.castSucc_ne_last x₀ h'.symm
          · exact Fin.castSucc_ne_last y₀ h'.symm
        obtain ⟨⟨t1, t2, t3⟩, ht, ht1, ht2, ht3, hf_eq⟩ := (mem_listToTriang_iff hvalP _).mp hf_img
        have hbit : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx x₀.val y₀.val) = true := by
          rw [testBit_fsLinkEdgesMask]
          refine ⟨(t1, t2, t3), ht, ?_⟩
          have ht_ord := hvalP'.1 (t1, t2, t3) ht; simp only at ht_ord
          have hv_in : v₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hx_in : x₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hy_in : y₀ ∈ ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) := by rw [← hf_eq]; simp
          have hxy_ne : x₀ ≠ y₀ := by
            intro h'; have := cv.injective (hx'.trans (by rw [h', ← hy']))
            have hv := congrArg Fin.val this; simp only [nextFin] at hv
            by_cases hl : i.val + 1 = dv
            · rw [hl, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hxv_ne : x₀ ≠ v₀ := fun h => hcv i (hx'.trans (by rw [h]))
          have hyv_ne : y₀ ≠ v₀ := fun h => hcv (nextFin (by omega) i) (hy'.trans (by rw [h]))
          simp only [mem_insert, mem_singleton] at hv_in hx_in hy_in
          rcases hv_in with hv1 | hv2 | hv3
          · left; refine ⟨(congrArg Fin.val hv1).symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h1.trans hv1.symm))
            all_goals try (exfalso; exact hyv_ne (h1'.trans hv1.symm))
            all_goals try (exfalso; exact hxy_ne (h2.trans h2'.symm))
            all_goals try (exfalso; exact hxy_ne (h3.trans h3'.symm))
            · rw [congrArg Fin.val h2, congrArg Fin.val h3']
            · rw [congrArg Fin.val h3, congrArg Fin.val h2', pairIdx_comm]
          · right; left
            have hv2' : v₀.val = t2 := congrArg Fin.val hv2
            dsimp only
            refine ⟨by omega, hv2'.symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h2.trans hv2.symm))
            all_goals try (exfalso; exact hyv_ne (h2'.trans hv2.symm))
            all_goals try (exfalso; exact hxy_ne (h1.trans h1'.symm))
            all_goals try (exfalso; exact hxy_ne (h3.trans h3'.symm))
            · rw [congrArg Fin.val h1, congrArg Fin.val h3']
            · rw [congrArg Fin.val h3, congrArg Fin.val h1', pairIdx_comm]
          · right; right
            have hv3' : v₀.val = t3 := congrArg Fin.val hv3
            dsimp only
            refine ⟨by omega, by omega, hv3'.symm, ?_⟩
            rcases hx_in with h1 | h2 | h3 <;> rcases hy_in with h1' | h2' | h3' <;>
              try (exfalso; exact hxv_ne (h3.trans hv3.symm))
            all_goals try (exfalso; exact hyv_ne (h3'.trans hv3.symm))
            all_goals try (exfalso; exact hxy_ne (h1.trans h1'.symm))
            all_goals try (exfalso; exact hxy_ne (h2.trans h2'.symm))
            · rw [congrArg Fin.val h1, congrArg Fin.val h2']
            · rw [congrArg Fin.val h2, congrArg Fin.val h1', pairIdx_comm]
        rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit
        obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit
        have hp_rot : (p1, p2) ∈ cyclicPairs (rotateTo a' cyc) := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
        obtain ⟨hp1, hp2, hp12, _, _, _, hnotboth⟩ := hpair_lift p1 p2 hp_rot
        have hxy_ne_val : x₀.val ≠ y₀.val := by
          intro h'; have h'' : x₀ = y₀ := Fin.ext h'
          have := cv.injective (hx'.trans (by rw [h'', ← hy']))
          have hv := congrArg Fin.val this; simp only [nextFin] at hv
          by_cases hl : i.val + 1 = dv
          · rw [hl, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        refine ⟨(p1, p2), hp_rot, ?_⟩
        simp only [inW, decide_eq_false_iff_not]
        rintro ⟨_, _, hfw⟩
        apply hnotboth
        refine ⟨?_, hfw⟩
        rcases (pairIdx_eq_iff hp12 hxy_ne_val).mp hp_idx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : (⟨p1, hp1⟩ : Fin m) = x₀ := Fin.ext h1
          have e2 : (⟨p2, hp2⟩ : Fin m) = y₀ := Fin.ext h2
          rwa [e1, e2]
        · have e1 : (⟨p1, hp1⟩ : Fin m) = y₀ := Fin.ext h1
          have e2 : (⟨p2, hp2⟩ : Fin m) = x₀ := Fin.ext h2
          rw [e1, e2]; convert hfx' using 1; ext u; simp; tauto
  have hs_ne : s₀ ≠ s₁ := by
    intro heq; subst heq
    obtain ⟨pW, hpW, hW⟩ := hex_W
    obtain ⟨pV, hpV, hV⟩ := hex_V
    have h1 : inW pW.1 pW.2 = s₀ := by
      rcases (hrot_pairs_iff pW).mp hpW with h' | h'
      · exact hs₀ pW h'
      · exact hs₁ pW h'
    have h2 : inW pV.1 pV.2 = s₀ := by
      rcases (hrot_pairs_iff pV).mp hpV with h' | h'
      · exact hs₀ pV h'
      · exact hs₁ pV h'
    rw [hW] at h1; rw [hV] at h2; rw [← h1] at h2; cases h2
  -- Choose `side := if s₀ then 0 else 1`, and invoke `all_levels_covered`!
  let side : Nat := if s₀ then 0 else 1
  have hside_lt : side < 2 := by dsimp [side]; split_ifs <;> omega
  obtain ⟨cid, hcid, permWord, hrow⟩ :=
    all_levels_covered (m + 1) (by omega) (by omega) pid hpid v₀.val v₀.isLt a' b' side hab_pairs hside_lt
  simp only [checkOneRow, Bool.and_eq_true, beq_iff_eq, Nat.add_sub_cancel] at hrow
  obtain ⟨hperm_ok, hmask_eq⟩ := hrow
  obtain ⟨τ, hτ⟩ := checkPerm_sound hperm_ok
  refine ⟨cid, hcid, τ.symm, ?_⟩
  -- Prove `relabel τ.symm (decodeTriang (m + 1) (mapWord (m + 1) cid)) = F`,
  -- equivalently `relabel τ F = decodeTriang (m + 1) (mapWord (m + 1) cid)`!
  suffices hrel : relabel τ F = decodeTriang (m + 1) (mapWord (m + 1) cid) by
    rw [← hrel, relabel_symm_relabel]
  -- Show that `moved.testBit (pairIdx x y) = inW x y` for every link edge `(x, y)` of `v₀` in `fsP`.
  have h_arc := arcEdgeMasks_split_arcs (a := a') (b := b') (mid2 := mid2) hb'_not_mid1
  have h_arc_cyc : arcEdgeMasks cyc a' b' = arcEdgeMasks (a' :: (mid1 ++ b' :: mid2)) a' b' := by
    unfold arcEdgeMasks
    rw [hrot_mid]
    simp [rotateTo, rotateTo.go]
  -- Extract `moved` bitmask equality on all `(x, y)` in `cyclicPairs (rotateTo a' cyc)`.
  let moved := if side == 0 then (arcEdgeMasks cyc a' b').1 else (arcEdgeMasks cyc a' b').2 ^^^ (arcEdgeMasks cyc a' b').1
  have hmoved_eq : ∀ x y, (x, y) ∈ cyclicPairs (rotateTo a' cyc) →
      moved.testBit (pairIdx x y) = inW x y := by
    intro x y hxy
    have hf_spec : ∀ k, (arcEdgeMasks cyc a' b').1.testBit k =
        fwdList.any (fun p => pairIdx p.1 p.2 == k) := by
      rw [h_arc_cyc]; exact h_arc.1
    have ha_spec : ∀ k, (arcEdgeMasks cyc a' b').2.testBit k =
        (fwdList.any (fun p => pairIdx p.1 p.2 == k) || bwdList.any (fun p => pairIdx p.1 p.2 == k)) := by
      rw [h_arc_cyc]; exact h_arc.2
    -- `fwdList` and `bwdList` have disjoint `pairIdx` sets (since `s₀ ≠ s₁` and `inW` is constant on each!).
    have hdisj_idx : ∀ k, ¬ (fwdList.any (fun p => pairIdx p.1 p.2 == k) = true ∧
                             bwdList.any (fun p => pairIdx p.1 p.2 == k) = true) := by
      intro k ⟨hf1, hb1⟩
      rw [List.any_eq_true] at hf1 hb1
      obtain ⟨p1, hp1, hk1⟩ := hf1
      obtain ⟨p2, hp2, hk2⟩ := hb1
      simp only [beq_iff_eq] at hk1 hk2
      have hp1_r := (hrot_pairs_iff p1).mpr (Or.inl hp1)
      have hp2_r := (hrot_pairs_iff p2).mpr (Or.inr hp2)
      obtain ⟨hx1, hy1, hne1, _, _, _, _⟩ := hpair_lift p1.1 p1.2 hp1_r
      obtain ⟨hx2, hy2, hne2, _, _, _, _⟩ := hpair_lift p2.1 p2.2 hp2_r
      have heq_inW : inW p1.1 p1.2 = inW p2.1 p2.2 := by
        rcases (pairIdx_eq_iff hne1 hne2).mp (hk1.trans hk2.symm) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · simp only [inW, e1, e2]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
      rw [hs₀ p1 hp1, hs₁ p2 hp2] at heq_inW
      exact hs_ne heq_inW
    rcases (hrot_pairs_iff (x, y)).mp hxy with hf_mem | hb_mem
    · have hf_true : fwdList.any (fun p => pairIdx p.1 p.2 == pairIdx x y) = true :=
        List.any_eq_true.mpr ⟨(x, y), hf_mem, by simp⟩
      have hb_false : bwdList.any (fun p => pairIdx p.1 p.2 == pairIdx x y) = false :=
        Bool.eq_false_iff.mpr (fun h => hdisj_idx _ ⟨hf_true, h⟩)
      rw [hs₀ (x, y) hf_mem]
      cases s₀
      · simp [moved, side, Nat.testBit_xor, hf_spec, ha_spec, hf_true, hb_false]
      · simp [moved, side, hf_spec, hf_true]
    · have hb_true : bwdList.any (fun p => pairIdx p.1 p.2 == pairIdx x y) = true :=
        List.any_eq_true.mpr ⟨(x, y), hb_mem, by simp⟩
      have hf_false : fwdList.any (fun p => pairIdx p.1 p.2 == pairIdx x y) = false :=
        Bool.eq_false_iff.mpr (fun h => hdisj_idx _ ⟨h, hb_true⟩)
      rw [hs₁ (x, y) hb_mem]
      cases s₀ <;> cases s₁
      · exact (hs_ne rfl).elim
      · simp [moved, side, Nat.testBit_xor, hf_spec, ha_spec, hf_false, hb_true]
      · simp [moved, side, hf_spec, hf_false]
      · exact (hs_ne rfl).elim
  -- Now compare `relabel τ F` and `decodeTriang (m + 1) (mapWord (m + 1) cid)` via `testBit`!
  let fsC := decodeFaces (2 * (m + 1) - 4) (mapWord (m + 1) cid)
  have hvalC : checkFacesValid (m + 1) fsC = true := all_maps_valid (m + 1) (by omega) (by omega) cid hcid
  have hvalC' := hvalC
  simp only [checkFacesValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvalC'
  have hmaskC : mapMask (m + 1) cid = facesMask fsC := by
    have hm_cases : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (maskL5_eq cid hcid).symm
    · exact (maskL6_eq cid hcid).symm
    · exact (maskL7_eq cid hcid).symm
    · exact (maskL8_eq cid hcid).symm
    · exact (maskL9_eq cid hcid).symm
    · exact (maskL10_eq cid hcid).symm
    · exact (maskL11_eq cid hcid).symm
  rw [hmaskC] at hmask_eq
  -- Show: for every `k : Nat`, `(splitImageMask ...).testBit k = true ↔ ∃ f ∈ relabel τ F, ...`
  have hsplit_bit : ∀ k, (splitImageMask m fsP v₀.val a' b' side cyc permWord).testBit k = true ↔
      ∃ f ∈ F, ∃ (x y z : Fin (m + 1)), f = {x, y, z} ∧
        let (p, q, r) := sort3 (τ x).val (τ y).val (τ z).val
        triIdx p q r = k := by
    intro k
    unfold splitImageMask
    dsimp only
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rw [testBit_splitImageMask_fold]
    simp only [Nat.zero_testBit, Bool.false_or, testBit_triBit, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    have hp_eq : ∀ u : Fin (m + 1), permAt permWord u.val = (τ u).val := fun u => (hτ u).symm
    have hp_v : permAt permWord v₀.val = (τ v₀.castSucc).val := hp_eq v₀.castSucc
    have hp_w : permAt permWord m = (τ (Fin.last m)).val := hp_eq (Fin.last m)
    have hp_fin : ∀ (u : Nat) (hu : u < m), permAt permWord u = (τ (⟨u, hu⟩ : Fin m).castSucc).val :=
      fun u hu => hp_eq (⟨u, hu⟩ : Fin m).castSucc
    have hmov_def : (if side = 0 then (arcEdgeMasks cyc a' b').1
        else (arcEdgeMasks cyc a' b').2 ^^^ (arcEdgeMasks cyc a' b').1) = moved := by
      simp [moved]
    constructor
    · rintro ((⟨⟨t1, t2, t3⟩, ht, hcond⟩ | hfa_bit) | hfb_bit)
      · have ht_ord := hvalP'.1 (t1, t2, t3) ht; simp only at ht_ord
        have ht1 : t1 < m := by omega
        have ht2 : t2 < m := by omega
        have ht3 : t3 < m := by omega
        have hface_P : ({⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩} : Finset (Fin m)) ∈ contractFaces v₀ F := by
          rw [hEq]; exact (mem_listToTriang_iff hvalP _).mpr ⟨(t1, t2, t3), ht, ht1, ht2, ht3, rfl⟩
        by_cases h1v : t1 = v₀.val
        · simp only [h1v, ite_true, hmov_def] at hcond
          have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t2 t3) = true := by
            rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inl ⟨h1v, rfl⟩⟩
          rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
          obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
          have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
          obtain ⟨hp1, hp2, hp12, _, _, hp_or, _⟩ := hpair_lift p1 p2 hp_rot
          have hpeq := (pairIdx_eq_iff hp12 (show t2 ≠ t3 by omega)).mp hp_idx
          have hm_eq : moved.testBit (pairIdx t2 t3) = inW t2 t3 := by
            rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
            rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
          rw [hm_eq] at hcond
          cases hw_b : inW t2 t3
          · -- inV case: `{v₀.castSucc, t2, t3} ∈ F`
            have hfv : ({v₀.castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
              have hnotw : ¬ ({Fin.last m, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
                intro hw'
                have : inW t2 t3 = true := by simp only [inW, decide_eq_true_eq]; exact ⟨ht2, ht3, hw'⟩
                rw [hw_b] at this; cases this
              rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hp_or.resolve_right hnotw
              · rcases hp_or with hv' | hw'
                · simpa [Finset.pair_comm] using hv'
                · exact (hnotw (by simpa [Finset.pair_comm] using hw')).elim
            refine ⟨_, hfv, v₀.castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc, rfl, ?_⟩
            simpa [hw_b, hp_v, hp_fin t2 ht2, hp_fin t3 ht3] using hcond
          · -- inW case: `{Fin.last m, t2, t3} ∈ F`
            have hfw : ({Fin.last m, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
              simp only [inW, decide_eq_true_eq] at hw_b
              obtain ⟨_, _, hfw⟩ := hw_b; exact hfw
            refine ⟨_, hfw, Fin.last m, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc, rfl, ?_⟩
            simpa [hw_b, hp_w, hp_fin t2 ht2, hp_fin t3 ht3] using hcond
        · by_cases h2v : t2 = v₀.val
          · simp only [h1v, h2v, ite_false, ite_true, hmov_def] at hcond
            have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t1 t3) = true := by
              rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inr (Or.inl ⟨h1v, h2v, rfl⟩)⟩
            rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
            obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
            have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
            obtain ⟨hp1, hp2, hp12, _, _, hp_or, _⟩ := hpair_lift p1 p2 hp_rot
            have hpeq := (pairIdx_eq_iff hp12 (show t1 ≠ t3 by omega)).mp hp_idx
            have hm_eq : moved.testBit (pairIdx t1 t3) = inW t1 t3 := by
              rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
              rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
                constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
            rw [hm_eq] at hcond
            cases hw_b : inW t1 t3
            · have hfv : ({(⟨t1, ht1⟩ : Fin m).castSucc, v₀.castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
                have hnotw : ¬ ({Fin.last m, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
                  intro hw'
                  have : inW t1 t3 = true := by simp only [inW, decide_eq_true_eq]; exact ⟨ht1, ht3, hw'⟩
                  rw [hw_b] at this; cases this
                rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [Finset.insert_comm] using hp_or.resolve_right hnotw
                · rcases hp_or with hv' | hw'
                  · rw [Finset.insert_comm] at hv'; simpa [Finset.pair_comm, Finset.insert_comm] using hv'
                  · exact (hnotw (by simpa [Finset.pair_comm] using hw')).elim
              refine ⟨_, hfv, (⟨t1, ht1⟩ : Fin m).castSucc, v₀.castSucc, (⟨t3, ht3⟩ : Fin m).castSucc, rfl, ?_⟩
              simpa [hw_b, hp_v, hp_fin t1 ht1, hp_fin t3 ht3] using hcond
            · have hfw : ({(⟨t1, ht1⟩ : Fin m).castSucc, Fin.last m, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
                simp only [inW, decide_eq_true_eq] at hw_b
                obtain ⟨_, _, hfw⟩ := hw_b; simpa [Finset.insert_comm] using hfw
              refine ⟨_, hfw, (⟨t1, ht1⟩ : Fin m).castSucc, Fin.last m, (⟨t3, ht3⟩ : Fin m).castSucc, rfl, ?_⟩
              simpa [hw_b, hp_w, hp_fin t1 ht1, hp_fin t3 ht3] using hcond
          · by_cases h3v : t3 = v₀.val
            · simp only [h1v, h2v, h3v, ite_false, ite_true, hmov_def] at hcond
              have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t1 t2) = true := by
                rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inr (Or.inr ⟨h1v, h2v, h3v, rfl⟩)⟩
              rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
              obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
              have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
              obtain ⟨hp1, hp2, hp12, _, _, hp_or, _⟩ := hpair_lift p1 p2 hp_rot
              have hpeq := (pairIdx_eq_iff hp12 (show t1 ≠ t2 by omega)).mp hp_idx
              have hm_eq : moved.testBit (pairIdx t1 t2) = inW t1 t2 := by
                rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
                rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
                  constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
              rw [hm_eq] at hcond
              cases hw_b : inW t1 t2
              · have hfv : ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, v₀.castSucc} : Finset (Fin (m + 1))) ∈ F := by
                  have hnotw : ¬ ({Fin.last m, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := by
                    intro hw'
                    have : inW t1 t2 = true := by simp only [inW, decide_eq_true_eq]; exact ⟨ht1, ht2, hw'⟩
                    rw [hw_b] at this; cases this
                  rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have h' := hp_or.resolve_right hnotw
                    rw [Finset.insert_comm, Finset.pair_comm] at h'; exact h'
                  · rcases hp_or with hv' | hw'
                    · rw [Finset.insert_comm, Finset.pair_comm] at hv'
                      simpa [Finset.insert_comm] using hv'
                    · exact (hnotw (by simpa [Finset.pair_comm] using hw')).elim
                refine ⟨_, hfv, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, v₀.castSucc, rfl, ?_⟩
                simpa [hw_b, hp_v, hp_fin t1 ht1, hp_fin t2 ht2] using hcond
              · have hfw : ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, Fin.last m} : Finset (Fin (m + 1))) ∈ F := by
                  simp only [inW, decide_eq_true_eq] at hw_b
                  obtain ⟨_, _, hfw⟩ := hw_b
                  rw [Finset.insert_comm, Finset.pair_comm] at hfw; exact hfw
                refine ⟨_, hfw, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, Fin.last m, rfl, ?_⟩
                simpa [hw_b, hp_w, hp_fin t1 ht1, hp_fin t2 ht2] using hcond
            · -- Non-incident face: neither `v₀` nor `Fin.last m` is in it!
              simp only [h1v, h2v, h3v, ite_false] at hcond
              obtain ⟨f₀, hf₀, hf₀_img⟩ := Finset.mem_image.mp hface_P
              simp only [mem_filter] at hf₀
              have h_in : ∀ (q : Fin m), q ≠ v₀ → q ∈ f₀.image (contractMap v₀) → q.castSucc ∈ f₀ := by
                intro q hqv hmq
                obtain ⟨u, huf, huq⟩ := Finset.mem_image.mp hmq
                cases u using Fin.lastCases with
                | last => rw [contractMap_last] at huq; exact (hqv huq.symm).elim
                | cast u' => rw [contractMap_castSucc] at huq; subst huq; exact huf
              have hf₀_eq : f₀ = {(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} := by
                have hsub : ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ⊆ f₀ := by
                  intro u hu; simp only [mem_insert, mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact h_in ⟨t1, ht1⟩ (fun h => h1v (congrArg Fin.val h)) (by rw [hf₀_img]; simp)
                  · exact h_in ⟨t2, ht2⟩ (fun h => h2v (congrArg Fin.val h)) (by rw [hf₀_img]; simp)
                  · exact h_in ⟨t3, ht3⟩ (fun h => h3v (congrArg Fin.val h)) (by rw [hf₀_img]; simp)
                have hc3 : ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
                    Finset.card_pair (by simp [Fin.ext_iff]; omega)]
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles f₀ hf₀.1, hc3])).symm
              refine ⟨f₀, hf₀.1, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc, hf₀_eq, ?_⟩
              simpa [hp_fin t1 ht1, hp_fin t2 ht2, hp_fin t3 ht3] using hcond
      · -- Face `{v₀.castSucc, Fin.last m, a'}`
        rcases le_total a₀.val b₀.val with hab_le | hba_le
        · have ha'_eq : a' = a₀.val := min_eq_left hab_le
          refine ⟨_, S.hfa, v₀.castSucc, Fin.last m, a₀.castSucc, rfl, ?_⟩
          simpa [ha'_eq, hp_v, hp_w, hp_fin a₀.val a₀.isLt] using hfa_bit
        · have ha'_eq : a' = b₀.val := min_eq_right hba_le
          refine ⟨_, S.hfb, v₀.castSucc, Fin.last m, b₀.castSucc, rfl, ?_⟩
          simpa [ha'_eq, hp_v, hp_w, hp_fin b₀.val b₀.isLt] using hfa_bit
      · -- Face `{v₀.castSucc, Fin.last m, b'}`
        rcases le_total a₀.val b₀.val with hab_le | hba_le
        · have hb'_eq : b' = b₀.val := max_eq_right hab_le
          refine ⟨_, S.hfb, v₀.castSucc, Fin.last m, b₀.castSucc, rfl, ?_⟩
          simpa [hb'_eq, hp_v, hp_w, hp_fin b₀.val b₀.isLt] using hfb_bit
        · have hb'_eq : b' = a₀.val := max_eq_left hba_le
          refine ⟨_, S.hfa, v₀.castSucc, Fin.last m, a₀.castSucc, rfl, ?_⟩
          simpa [hb'_eq, hp_v, hp_w, hp_fin a₀.val a₀.isLt] using hfb_bit
    · -- Reverse direction: every face of `F` sets its bit in `splitImageMask`!
      rintro ⟨f, hfF, x, y, z, rfl, hk⟩
      by_cases hvw : v₀.castSucc ∈ ({x, y, z} : Finset (Fin (m + 1))) ∧ Fin.last m ∈ ({x, y, z} : Finset (Fin (m + 1)))
      · have hinc : ({x, y, z} : Finset (Fin (m + 1))) ∈ incidentFaces F {v₀.castSucc, Fin.last m} := by
          refine Finset.mem_filter.mpr ⟨hfF, fun u hu => ?_⟩
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl <;> [exact hvw.1; exact hvw.2]
        rw [S.incident_vw_eq] at hinc
        simp only [mem_insert, mem_singleton] at hinc
        have hsort_eq : ∀ u₁ u₂ u₃ : Fin (m + 1),
            ({x, y, z} : Finset (Fin (m + 1))) = {u₁, u₂, u₃} →
            sort3 (τ x).val (τ y).val (τ z).val = sort3 (τ u₁).val (τ u₂).val (τ u₃).val := by
          intro u₁ u₂ u₃ hset
          have hcard3 : ({x, y, z} : Finset (Fin (m + 1))).card = 3 := S.hSphere.all_triangles _ hfF
          have hne_xyz : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
            by_contra h; push Not at h
            have hle : ({x, y, z} : Finset (Fin (m + 1))).card ≤ 2 := by
              by_cases h1 : x = y
              · rw [h1, Finset.insert_idem]; exact Finset.card_le_two
              · by_cases h2 : x = z
                · rw [h2, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
                · rw [h h1 h2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
            omega
          have hne_u : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
            rw [hset] at hcard3
            by_contra h; push Not at h
            have hle : ({u₁, u₂, u₃} : Finset (Fin (m + 1))).card ≤ 2 := by
              by_cases h1 : u₁ = u₂
              · rw [h1, Finset.insert_idem]; exact Finset.card_le_two
              · by_cases h2 : u₁ = u₃
                · rw [h2, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
                · rw [h h1 h2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
            omega
          have h1 := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.1))
            (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.1)) (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.2))
          have h2 := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hne_u.1))
            (Fin.val_ne_of_ne (τ.injective.ne hne_u.2.1)) (Fin.val_ne_of_ne (τ.injective.ne hne_u.2.2))
          rcases hs1 : sort3 (τ x).val (τ y).val (τ z).val with ⟨p1, q1, r1⟩
          rcases hs2 : sort3 (τ u₁).val (τ u₂).val (τ u₃).val with ⟨p2, q2, r2⟩
          rw [hs1] at h1; rw [hs2] at h2
          have hmem_same : ∀ w, (w = p1 ∨ w = q1 ∨ w = r1) ↔ (w = p2 ∨ w = q2 ∨ w = r2) := by
            intro w
            have m1 := sort3_mem_iff (τ x).val (τ y).val (τ z).val w
            have m2 := sort3_mem_iff (τ u₁).val (τ u₂).val (τ u₃).val w
            rw [hs1] at m1; rw [hs2] at m2
            simp only at m1 m2
            rw [m1, m2]
            have hset_img : ({τ x, τ y, τ z} : Finset (Fin (m + 1))) = {τ u₁, τ u₂, τ u₃} := by
              have := congrArg (Finset.image τ) hset; simpa using this
            constructor <;> rintro (rfl | rfl | rfl)
            · have hm : τ x ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ y ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ z ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₁ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₂ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₃ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
          have hp1_in := (hmem_same p1).mp (Or.inl rfl)
          have hq1_in := (hmem_same q1).mp (Or.inr (Or.inl rfl))
          have hr1_in := (hmem_same r1).mp (Or.inr (Or.inr rfl))
          have hp2_in := (hmem_same p2).mpr (Or.inl rfl)
          have hr2_in := (hmem_same r2).mpr (Or.inr (Or.inr rfl))
          have ep : p1 = p2 := by omega
          have er : r1 = r2 := by omega
          have eq : q1 = q2 := by omega
          rw [ep, eq, er]
        have hp_v : permAt permWord v₀.val = (τ v₀.castSucc).val := hp_eq v₀.castSucc
        have hp_w : permAt permWord m = (τ (Fin.last m)).val := hp_eq (Fin.last m)
        have hp_a : permAt permWord a₀.val = (τ a₀.castSucc).val := hp_eq a₀.castSucc
        have hp_b : permAt permWord b₀.val = (τ b₀.castSucc).val := hp_eq b₀.castSucc
        rcases hinc with hfa_eq | hfb_eq
        · have hs := hsort_eq v₀.castSucc (Fin.last m) a₀.castSucc hfa_eq
          rw [hs] at hk
          rcases le_total a₀.val b₀.val with hab_le | hba_le
          · left; right; simpa [a', min_eq_left hab_le, hp_v, hp_w, hp_a] using hk
          · right; simpa [b', max_eq_left hba_le, hp_v, hp_w, hp_a] using hk
        · have hs := hsort_eq v₀.castSucc (Fin.last m) b₀.castSucc hfb_eq
          rw [hs] at hk
          rcases le_total a₀.val b₀.val with hab_le | hba_le
          · right; simpa [b', max_eq_right hab_le, hp_v, hp_w, hp_b] using hk
          · left; right; simpa [a', min_eq_right hba_le, hp_v, hp_w, hp_b] using hk
      · -- Face in `remFaces v₀ F`: its image under `contractMap v₀` is in `fsP`!
        left; left
        have hf_rem : ({x, y, z} : Finset (Fin (m + 1))).image (contractMap v₀) ∈ decodeTriang m (mapWord m pid) := by
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨{x, y, z}, Finset.mem_filter.mpr ⟨hfF, hvw⟩, rfl⟩
        obtain ⟨⟨t1, t2, t3⟩, ht, ht1, ht2, ht3, hf_eq⟩ := (mem_listToTriang_iff hvalP _).mp hf_rem
        have ht_ord := hvalP'.1 (t1, t2, t3) ht; simp only at ht_ord
        refine ⟨(t1, t2, t3), ht, ?_⟩
        -- Helper: `sort3` of a permutation of `{τ x, τ y, τ z}` equals `sort3 (τ x) (τ y) (τ z)`!
        have hsort_perm : ∀ u₁ u₂ u₃ : Fin (m + 1),
            ({x, y, z} : Finset (Fin (m + 1))) = {u₁, u₂, u₃} →
            let (p, q, r) := sort3 (τ u₁).val (τ u₂).val (τ u₃).val
            triIdx p q r = k := by
          intro u₁ u₂ u₃ hset
          have hcard3 : ({x, y, z} : Finset (Fin (m + 1))).card = 3 := S.hSphere.all_triangles _ hfF
          have hne_xyz : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
            by_contra h; push Not at h
            have hle : ({x, y, z} : Finset (Fin (m + 1))).card ≤ 2 := by
              by_cases h1 : x = y
              · rw [h1, Finset.insert_idem]; exact Finset.card_le_two
              · by_cases h2 : x = z
                · rw [h2, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
                · rw [h h1 h2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
            omega
          have hne_u : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
            rw [hset] at hcard3
            by_contra h; push Not at h
            have hle : ({u₁, u₂, u₃} : Finset (Fin (m + 1))).card ≤ 2 := by
              by_cases h1 : u₁ = u₂
              · rw [h1, Finset.insert_idem]; exact Finset.card_le_two
              · by_cases h2 : u₁ = u₃
                · rw [h2, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
                · rw [h h1 h2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
            omega
          have h1 := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.1))
            (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.1)) (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.2))
          have h2 := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hne_u.1))
            (Fin.val_ne_of_ne (τ.injective.ne hne_u.2.1)) (Fin.val_ne_of_ne (τ.injective.ne hne_u.2.2))
          rcases hs1 : sort3 (τ x).val (τ y).val (τ z).val with ⟨p1, q1, r1⟩
          rcases hs2 : sort3 (τ u₁).val (τ u₂).val (τ u₃).val with ⟨p2, q2, r2⟩
          rw [hs1] at h1 hk; rw [hs2] at h2
          have hmem_same : ∀ w, (w = p1 ∨ w = q1 ∨ w = r1) ↔ (w = p2 ∨ w = q2 ∨ w = r2) := by
            intro w
            have m1 := sort3_mem_iff (τ x).val (τ y).val (τ z).val w
            have m2 := sort3_mem_iff (τ u₁).val (τ u₂).val (τ u₃).val w
            rw [hs1] at m1; rw [hs2] at m2; simp only at m1 m2; rw [m1, m2]
            have hset_img : ({τ x, τ y, τ z} : Finset (Fin (m + 1))) = {τ u₁, τ u₂, τ u₃} := by
              have := congrArg (Finset.image τ) hset; simpa using this
            constructor <;> rintro (rfl | rfl | rfl)
            · have hm : τ x ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ y ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ z ∈ ({τ u₁, τ u₂, τ u₃} : Finset (Fin (m + 1))) := by rw [← hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₁ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₂ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
            · have hm : τ u₃ ∈ ({τ x, τ y, τ z} : Finset (Fin (m + 1))) := by rw [hset_img]; simp
              simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h <;> simp [h]
          have hp1_in := (hmem_same p1).mp (Or.inl rfl)
          have hq1_in := (hmem_same q1).mp (Or.inr (Or.inl rfl))
          have hr1_in := (hmem_same r1).mp (Or.inr (Or.inr rfl))
          have hp2_in := (hmem_same p2).mpr (Or.inl rfl)
          have hr2_in := (hmem_same r2).mpr (Or.inr (Or.inr rfl))
          have ep : p1 = p2 := by omega
          have er : r1 = r2 := by omega
          have eq : q1 = q2 := by omega
          rw [← ep, ← eq, ← er]; exact hk
        -- Recover `{x, y, z}` as `{u_v, t_other1, t_other2}` depending on whether `t1, t2, t3 = v₀.val`.
        have hlift_nonv : ∀ (q : Fin m), q ≠ v₀ → q ∈ ({x, y, z} : Finset (Fin (m + 1))).image (contractMap v₀) →
            q.castSucc ∈ ({x, y, z} : Finset (Fin (m + 1))) := by
          intro q hqv hmq
          obtain ⟨u, huf, huq⟩ := Finset.mem_image.mp hmq
          cases u using Fin.lastCases with
          | last => rw [contractMap_last] at huq; exact (hqv huq.symm).elim
          | cast u' => rw [contractMap_castSucc] at huq; subst huq; exact huf
        have hlift_v : v₀ ∈ ({x, y, z} : Finset (Fin (m + 1))).image (contractMap v₀) →
            v₀.castSucc ∈ ({x, y, z} : Finset (Fin (m + 1))) ∨ Fin.last m ∈ ({x, y, z} : Finset (Fin (m + 1))) := by
          intro hmv
          obtain ⟨u, huf, huv⟩ := Finset.mem_image.mp hmv
          cases u using Fin.lastCases with
          | last => exact Or.inr huf
          | cast u' => rw [contractMap_castSucc] at huv; subst huv; exact Or.inl huf
        have heq_f_of_sub : ∀ u₁ u₂ u₃ : Fin (m + 1), u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
            u₁ ∈ ({x, y, z} : Finset (Fin (m + 1))) →
            u₂ ∈ ({x, y, z} : Finset (Fin (m + 1))) →
            u₃ ∈ ({x, y, z} : Finset (Fin (m + 1))) →
            ({x, y, z} : Finset (Fin (m + 1))) = {u₁, u₂, u₃} := by
          intro u₁ u₂ u₃ h12 h13 h23 m1 m2 m3
          have hsub : ({u₁, u₂, u₃} : Finset (Fin (m + 1))) ⊆ {x, y, z} := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
          have hc3 : ({u₁, u₂, u₃} : Finset (Fin (m + 1))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.hSphere.all_triangles _ hfF, hc3])).symm
        by_cases h1v : t1 = v₀.val
        · simp only [h1v, ite_true, hmov_def]
          have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t2 t3) = true := by
            rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inl ⟨h1v, rfl⟩⟩
          rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
          obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
          have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
          obtain ⟨hp1, hp2, hp12, _, _, _, _⟩ := hpair_lift p1 p2 hp_rot
          have hpeq := (pairIdx_eq_iff hp12 (show t2 ≠ t3 by omega)).mp hp_idx
          have hm_eq : moved.testBit (pairIdx t2 t3) = inW t2 t3 := by
            rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
            rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
              constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
          have ht2_in := hlift_nonv ⟨t2, ht2⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
          have ht3_in := hlift_nonv ⟨t3, ht3⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
          have hvw_in := hlift_v (by rw [hf_eq, show v₀ = ⟨t1, ht1⟩ from Fin.ext h1v.symm]; simp)
          rcases hvw_in with hv_in | hw_in
          · have hf_set := heq_f_of_sub v₀.castSucc (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
              hv_in ht2_in ht3_in
            have hnotw : inW t2 t3 = false := by
              simp only [inW, decide_eq_false_iff_not]; rintro ⟨_, _, hfw⟩
              have h1' : ({x, y, z} : Finset (Fin (m + 1))) ∈ ContractibleSetup.remFaces v₀ F :=
                Finset.mem_filter.mpr ⟨hfF, hvw⟩
              have h2' : ({Fin.last m, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈
                  ContractibleSetup.remFaces v₀ F := by
                refine Finset.mem_filter.mpr ⟨hfw, fun ⟨hv', _⟩ => ?_⟩
                simp only [mem_insert, mem_singleton] at hv'
                rcases hv' with h' | h' | h'
                · exact Fin.castSucc_ne_last v₀ h'
                · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
                · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
              have hsame := S.image_injOn_remFaces h1' h2' (by rw [hf_set]; simp)
              rw [hf_set] at hsame
              have : Fin.last m ∈ ({v₀.castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) := by
                rw [hsame]; simp
              simp only [mem_insert, mem_singleton] at this
              rcases this with h' | h' | h' <;> exact Fin.castSucc_ne_last _ h'.symm
            rw [hm_eq, hnotw]
            simpa [hp_v, hp_fin t2 ht2, hp_fin t3 ht3] using hsort_perm v₀.castSucc (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc hf_set
          · have hf_set := heq_f_of_sub (Fin.last m) (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc
              (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm (by simp [Fin.ext_iff]; omega)
              hw_in ht2_in ht3_in
            have hyesw : inW t2 t3 = true := by
              simp only [inW, decide_eq_true_eq]; exact ⟨ht2, ht3, hf_set ▸ hfF⟩
            rw [hm_eq, hyesw]
            simpa [hp_w, hp_fin t2 ht2, hp_fin t3 ht3] using hsort_perm (Fin.last m) (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc hf_set
        · by_cases h2v : t2 = v₀.val
          · simp only [h1v, h2v, ite_false, ite_true, hmov_def]
            have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t1 t3) = true := by
              rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inr (Or.inl ⟨h1v, h2v, rfl⟩)⟩
            rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
            obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
            have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
            obtain ⟨hp1, hp2, hp12, _, _, _, _⟩ := hpair_lift p1 p2 hp_rot
            have hpeq := (pairIdx_eq_iff hp12 (show t1 ≠ t3 by omega)).mp hp_idx
            have hm_eq : moved.testBit (pairIdx t1 t3) = inW t1 t3 := by
              rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
              rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
                constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
            have ht1_in := hlift_nonv ⟨t1, ht1⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
            have ht3_in := hlift_nonv ⟨t3, ht3⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
            have hvw_in := hlift_v (by rw [hf_eq, show v₀ = ⟨t2, ht2⟩ from Fin.ext h2v.symm]; simp)
            rcases hvw_in with hv_in | hw_in
            · have hf_set := heq_f_of_sub (⟨t1, ht1⟩ : Fin m).castSucc v₀.castSucc (⟨t3, ht3⟩ : Fin m).castSucc
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
                ht1_in hv_in ht3_in
              have hnotw : inW t1 t3 = false := by
                simp only [inW, decide_eq_false_iff_not]; rintro ⟨_, _, hfw⟩
                have h1' : ({x, y, z} : Finset (Fin (m + 1))) ∈ ContractibleSetup.remFaces v₀ F :=
                  Finset.mem_filter.mpr ⟨hfF, hvw⟩
                have h2' : ({Fin.last m, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈
                    ContractibleSetup.remFaces v₀ F := by
                  refine Finset.mem_filter.mpr ⟨hfw, fun ⟨hv', _⟩ => ?_⟩
                  simp only [mem_insert, mem_singleton] at hv'
                  rcases hv' with h' | h' | h'
                  · exact Fin.castSucc_ne_last v₀ h'
                  · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
                  · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
                have hsame := S.image_injOn_remFaces h1' h2' (by rw [hf_set]; simp [Finset.insert_comm])
                rw [hf_set] at hsame
                have : Fin.last m ∈ ({(⟨t1, ht1⟩ : Fin m).castSucc, v₀.castSucc, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) := by
                  rw [hsame]; simp
                simp only [mem_insert, mem_singleton] at this
                rcases this with h' | h' | h' <;> exact Fin.castSucc_ne_last _ h'.symm
              rw [hm_eq, hnotw]
              simpa [hp_v, hp_fin t1 ht1, hp_fin t3 ht3] using hsort_perm (⟨t1, ht1⟩ : Fin m).castSucc v₀.castSucc (⟨t3, ht3⟩ : Fin m).castSucc hf_set
            · have hf_set := heq_f_of_sub (⟨t1, ht1⟩ : Fin m).castSucc (Fin.last m) (⟨t3, ht3⟩ : Fin m).castSucc
                (Fin.castSucc_ne_last _) (by simp [Fin.ext_iff]; omega) (Fin.castSucc_ne_last _).symm
                ht1_in hw_in ht3_in
              have hyesw : inW t1 t3 = true := by
                simp only [inW, decide_eq_true_eq]
                have h' : ({(⟨t1, ht1⟩ : Fin m).castSucc, Fin.last m, (⟨t3, ht3⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈ F := hf_set ▸ hfF
                exact ⟨ht1, ht3, by simpa [Finset.insert_comm] using h'⟩
              rw [hm_eq, hyesw]
              simpa [hp_w, hp_fin t1 ht1, hp_fin t3 ht3] using hsort_perm (⟨t1, ht1⟩ : Fin m).castSucc (Fin.last m) (⟨t3, ht3⟩ : Fin m).castSucc hf_set
          · by_cases h3v : t3 = v₀.val
            · simp only [h1v, h2v, h3v, ite_false, ite_true, hmov_def]
              have hbit_le : (fsLinkEdgesMask fsP v₀.val).testBit (pairIdx t1 t2) = true := by
                rw [testBit_fsLinkEdgesMask]; exact ⟨(t1, t2, t3), ht, Or.inr (Or.inr ⟨h1v, h2v, h3v, rfl⟩)⟩
              rw [← hcyc_mask, testBit_cycleEdgesMask] at hbit_le
              obtain ⟨⟨p1, p2⟩, hp_cyc, hp_idx⟩ := hbit_le
              have hp_rot := (mem_cyclicPairs_rotateTo ha'_cyc _).mpr hp_cyc
              obtain ⟨hp1, hp2, hp12, _, _, _, _⟩ := hpair_lift p1 p2 hp_rot
              have hpeq := (pairIdx_eq_iff hp12 (show t1 ≠ t2 by omega)).mp hp_idx
              have hm_eq : moved.testBit (pairIdx t1 t2) = inW t1 t2 := by
                rw [← hp_idx, hmoved_eq p1 p2 hp_rot]
                rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · simp only [inW]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
                  constructor <;> rintro ⟨h1, h2, hf⟩ <;> exact ⟨h2, h1, by simpa [Finset.pair_comm] using hf⟩
              have ht1_in := hlift_nonv ⟨t1, ht1⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
              have ht2_in := hlift_nonv ⟨t2, ht2⟩ (fun h => by have := congrArg Fin.val h; simp only at this; omega) (by rw [hf_eq]; simp)
              have hvw_in := hlift_v (by rw [hf_eq, show v₀ = ⟨t3, ht3⟩ from Fin.ext h3v.symm]; simp)
              rcases hvw_in with hv_in | hw_in
              · have hf_set := heq_f_of_sub (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc v₀.castSucc
                  (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
                  ht1_in ht2_in hv_in
                have hnotw : inW t1 t2 = false := by
                  simp only [inW, decide_eq_false_iff_not]; rintro ⟨_, _, hfw⟩
                  have h1' : ({x, y, z} : Finset (Fin (m + 1))) ∈ ContractibleSetup.remFaces v₀ F :=
                    Finset.mem_filter.mpr ⟨hfF, hvw⟩
                  have h2' : ({Fin.last m, (⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc} : Finset (Fin (m + 1))) ∈
                      ContractibleSetup.remFaces v₀ F := by
                    refine Finset.mem_filter.mpr ⟨hfw, fun ⟨hv', _⟩ => ?_⟩
                    simp only [mem_insert, mem_singleton] at hv'
                    rcases hv' with h' | h' | h'
                    · exact Fin.castSucc_ne_last v₀ h'
                    · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
                    · have := congrArg Fin.val (Fin.castSucc_inj.mp h'); simp at this; omega
                  have hsame := S.image_injOn_remFaces h1' h2' (by
                    rw [hf_set]
                    simp only [Finset.image_insert, Finset.image_singleton, contractMap_castSucc, contractMap_last]
                    rw [Finset.pair_comm, Finset.insert_comm])
                  rw [hf_set] at hsame
                  have : Fin.last m ∈ ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, v₀.castSucc} : Finset (Fin (m + 1))) := by
                    rw [hsame]; simp
                  simp only [mem_insert, mem_singleton] at this
                  rcases this with h' | h' | h' <;> exact Fin.castSucc_ne_last _ h'.symm
                rw [hm_eq, hnotw]
                simpa [hp_v, hp_fin t1 ht1, hp_fin t2 ht2] using hsort_perm (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc v₀.castSucc hf_set
              · have hf_set := heq_f_of_sub (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc (Fin.last m)
                  (by simp [Fin.ext_iff]; omega) (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _)
                  ht1_in ht2_in hw_in
                have hyesw : inW t1 t2 = true := by
                  simp only [inW, decide_eq_true_eq]
                  have h' : ({(⟨t1, ht1⟩ : Fin m).castSucc, (⟨t2, ht2⟩ : Fin m).castSucc, Fin.last m} : Finset (Fin (m + 1))) ∈ F := hf_set ▸ hfF
                  rw [Finset.pair_comm, Finset.insert_comm] at h'
                  exact ⟨ht1, ht2, h'⟩
                rw [hm_eq, hyesw]
                simpa [hp_w, hp_fin t1 ht1, hp_fin t2 ht2] using hsort_perm (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc (Fin.last m) hf_set
            · simp only [h1v, h2v, h3v, ite_false]
              have ht1_in := hlift_nonv ⟨t1, ht1⟩ (fun h => h1v (congrArg Fin.val h)) (by rw [hf_eq]; simp)
              have ht2_in := hlift_nonv ⟨t2, ht2⟩ (fun h => h2v (congrArg Fin.val h)) (by rw [hf_eq]; simp)
              have ht3_in := hlift_nonv ⟨t3, ht3⟩ (fun h => h3v (congrArg Fin.val h)) (by rw [hf_eq]; simp)
              have hf_set := heq_f_of_sub (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
                ht1_in ht2_in ht3_in
              simpa [hp_fin t1 ht1, hp_fin t2 ht2, hp_fin t3 ht3] using hsort_perm (⟨t1, ht1⟩ : Fin m).castSucc (⟨t2, ht2⟩ : Fin m).castSucc (⟨t3, ht3⟩ : Fin m).castSucc hf_set
  -- Conclude `relabel τ F = decodeTriang (m + 1) (mapWord (m + 1) cid)` from `hmask_eq` + `hsplit_bit`!
  ext f'
  rw [relabel, mem_image, decodeTriang,
    show decodeFaces (2 * (m + 1) - 4) (mapWord (m + 1) cid) = fsC from rfl,
    mem_listToTriang_iff hvalC]
  constructor
  · rintro ⟨f, hfF, rfl⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (S.hSphere.all_triangles f hfF)
    rcases hs : sort3 (τ x).val (τ y).val (τ z).val with ⟨p, q, r⟩
    have hlt := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hxy))
      (Fin.val_ne_of_ne (τ.injective.ne hxz)) (Fin.val_ne_of_ne (τ.injective.ne hyz))
    rw [hs] at hlt
    have hbit : (facesMask fsC).testBit (triIdx p q r) = true := by
      rw [← hmask_eq, hsplit_bit]
      exact ⟨{x, y, z}, hfF, x, y, z, rfl, by rw [hs]⟩
    rw [testBit_facesMask] at hbit
    obtain ⟨⟨c1, c2, c3⟩, hc_mem, hc_eq⟩ := hbit
    have hc_ord := hvalC'.1 (c1, c2, c3) hc_mem; simp only at hc_ord
    have hsortC : sort3 c1 c2 c3 = (c1, c2, c3) := by
      simp [sort3, Nat.le_of_lt (show c1 < c2 by omega), Nat.le_of_lt (show c2 < c3 by omega)]
    rw [hsortC] at hc_eq
    simp only at hlt
    have ⟨e1, e2, e3⟩ := triIdx_injective (by omega) (by omega) hlt.1 hlt.2 hc_eq
    refine ⟨(c1, c2, c3), hc_mem, show c1 < m + 1 by omega, show c2 < m + 1 by omega, show c3 < m + 1 by omega, ?_⟩
    ext u
    have hm := sort3_mem_iff (τ x).val (τ y).val (τ z).val u.val
    rw [hs, ← e1, ← e2, ← e3] at hm
    simp only at hm
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inl rfl)
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inr (Or.inl rfl))
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inr (Or.inr rfl))
    · intro hu
      simp only [Fin.ext_iff] at hu
      rcases hm.mp hu with h1 | h2 | h3
      · exact ⟨x, Or.inl rfl, Fin.ext h1.symm⟩
      · exact ⟨y, Or.inr (Or.inl rfl), Fin.ext h2.symm⟩
      · exact ⟨z, Or.inr (Or.inr rfl), Fin.ext h3.symm⟩
  · rintro ⟨⟨c1, c2, c3⟩, hc_mem, hc1, hc2, hc3, rfl⟩
    have hc_ord := hvalC'.1 (c1, c2, c3) hc_mem; simp only at hc_ord
    have hsortC : sort3 c1 c2 c3 = (c1, c2, c3) := by
      simp [sort3, Nat.le_of_lt (show c1 < c2 by omega), Nat.le_of_lt (show c2 < c3 by omega)]
    have hbit : (splitImageMask m fsP v₀.val a' b' side cyc permWord).testBit (triIdx c1 c2 c3) = true := by
      rw [hmask_eq, testBit_facesMask]
      exact ⟨(c1, c2, c3), hc_mem, by rw [hsortC]⟩
    obtain ⟨f, hfF, x, y, z, rfl, hk⟩ := (hsplit_bit _).mp hbit
    have hcard3 : ({x, y, z} : Finset (Fin (m + 1))).card = 3 := S.hSphere.all_triangles _ hfF
    have hne_xyz : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      by_contra h; push Not at h
      have hle : ({x, y, z} : Finset (Fin (m + 1))).card ≤ 2 := by
        by_cases h1 : x = y
        · rw [h1, Finset.insert_idem]; exact Finset.card_le_two
        · by_cases h2 : x = z
          · rw [h2, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
          · rw [h h1 h2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact Finset.card_le_two
      omega
    rcases hs : sort3 (τ x).val (τ y).val (τ z).val with ⟨p, q, r⟩
    have hlt := sort3_lt_of_ne (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.1))
      (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.1)) (Fin.val_ne_of_ne (τ.injective.ne hne_xyz.2.2))
    rw [hs] at hlt hk
    simp only at hlt hk
    have ⟨e1, e2, e3⟩ := triIdx_injective hlt.1 hlt.2 (by omega) (by omega) hk
    refine ⟨{x, y, z}, hfF, ?_⟩
    ext u
    have hm := sort3_mem_iff (τ x).val (τ y).val (τ z).val u.val
    rw [hs, e1, e2, e3] at hm
    simp only at hm
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, rfl⟩
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inl rfl)
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inr (Or.inl rfl))
      · simp only [Fin.ext_iff]; exact hm.mpr (Or.inr (Or.inr rfl))
    · intro hu
      simp only [Fin.ext_iff] at hu
      rcases hm.mp hu with h1 | h2 | h3
      · exact ⟨x, Or.inl rfl, Fin.ext h1.symm⟩
      · exact ⟨y, Or.inr (Or.inl rfl), Fin.ext h2.symm⟩
      · exact ⟨z, Or.inr (Or.inr rfl), Fin.ext h3.symm⟩

/-! ### 4. Induction from `V = 4` to `V = 11` and final `catalog_complete` theorem -/

theorem catalog_induction :
    ∀ n : ℕ, 4 ≤ n → n ≤ 11 →
      ∀ F : Triangulation n, SimplicialSphere n F →
        ∃ cid < mapCount n, Isomorphic (decodeTriang n (mapWord n cid)) F := by
  intro n hn4 hn11
  have hsteps : ∀ k : ℕ, k ≤ 7 →
      ∀ F : Triangulation (k + 4), SimplicialSphere (k + 4) F →
        ∃ cid < mapCount (k + 4), Isomorphic (decodeTriang (k + 4) (mapWord (k + 4) cid)) F := by
    intro k
    induction k with
    | zero =>
      intro _ F hF
      refine ⟨0, by decide, Equiv.refl (Fin 4), ?_⟩
      rw [relabel_id, simplicialSphere_four_eq_tetrahedron hF]
      have hl4 : decodeTriang 4 (mapWord 4 0) = tetrahedron := by
        unfold decodeTriang
        rw [show 2 * 4 - 4 = 4 from rfl, level4_faces_eq]
        decide +kernel
      exact hl4
    | succ k ih =>
      intro hk F hF
      obtain ⟨σ₁, v₀, a₀, b₀, S₁⟩ := exists_contractible_setup (by omega : 4 ≤ k + 4) hF
      have hF' : SimplicialSphere (k + 4) (contractFaces v₀ (relabel σ₁ F)) :=
        S₁.simplicialSphere_contractFaces
      obtain ⟨pid, hpid, σ₀, hσ₀⟩ := ih (by omega) _ hF'
      let F₂ := relabel (liftPerm σ₀.symm) (relabel σ₁ F)
      have S₂ : ContractibleSetup F₂ (σ₀.symm v₀) (σ₀.symm a₀) (σ₀.symm b₀) :=
        S₁.relabel_lift σ₀.symm
      have hEq₂ : contractFaces (σ₀.symm v₀) F₂ = decodeTriang (k + 4) (mapWord (k + 4) pid) := by
        dsimp [F₂]
        rw [contractFaces_relabel_lift, ← hσ₀, relabel_symm_relabel]
      obtain ⟨cid, hcid, τ, hτ⟩ :=
        step_catalog_covered (by omega : 4 ≤ k + 4) (by omega : k + 4 ≤ 10) S₂ hpid hEq₂
      refine ⟨cid, hcid, τ.trans ((liftPerm σ₀.symm).symm.trans σ₁.symm), ?_⟩
      dsimp [F₂] at hτ
      rw [← relabel_comp, hτ, ← relabel_comp, relabel_symm_relabel, relabel_symm_relabel]
  intro F hF
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact hsteps k (by omega) F hF

/-- Equivalence between `CatalogDegreeTable.faces t` and `decodeTriang 11 (mapWord 11 t.val)`. -/
private lemma decodeFaces_eq_catalog_faces (t : Fin 1249) :
    listToTriangulation (CatalogDegreeTable.faces t) = decodeTriang 11 (mapWord 11 t.val) := by
  rw [level11_word_eq_catalog t]
  have hgen : ∀ (k : Nat) (w : Nat),
      ((List.range k).map (fun j =>
        let u := w / 1331 ^ j
        faceToFinset (⟨u % 11, Nat.mod_lt _ (by decide)⟩,
                      ⟨u / 11 % 11, Nat.mod_lt _ (by decide)⟩,
                      ⟨u / 121 % 11, Nat.mod_lt _ (by decide)⟩))).toFinset =
      listToTriang 11 (decodeFaces k w) := by
    intro k
    induction k with
    | zero => intro w; simp [listToTriang, decodeFaces]
    | succ k ih =>
      intro w
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.toFinset_cons]
      simp only [decodeFaces, listToTriang, List.map_cons, List.toFinset_cons]
      have hhead : faceToFinset (⟨w / 1331 ^ 0 % 11, Nat.mod_lt _ (by decide)⟩,
          ⟨w / 1331 ^ 0 / 11 % 11, Nat.mod_lt _ (by decide)⟩,
          ⟨w / 1331 ^ 0 / 121 % 11, Nat.mod_lt _ (by decide)⟩) =
          tripleToFinset 11 (w % 11, w / 11 % 11, w / 121 % 11) := by
        have h1 : w % 11 < 11 := Nat.mod_lt _ (by decide)
        have h2 : w / 11 % 11 < 11 := Nat.mod_lt _ (by decide)
        have h3 : w / 121 % 11 < 11 := Nat.mod_lt _ (by decide)
        simp [faceToFinset, tripleToFinset, h1, h2, h3]
      have htail : ((List.range k).map ((fun j =>
          let u := w / 1331 ^ j
          faceToFinset (⟨u % 11, Nat.mod_lt _ (by decide)⟩,
                        ⟨u / 11 % 11, Nat.mod_lt _ (by decide)⟩,
                        ⟨u / 121 % 11, Nat.mod_lt _ (by decide)⟩)) ∘ Nat.succ)).toFinset =
          listToTriang 11 (decodeFaces k (w / 1331)) := by
        rw [← ih (w / 1331)]
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]
      rw [hhead, htail]
      rfl
  simpa [listToTriangulation, CatalogDegreeTable.faces, CatalogDegreeTable.faceAt,
    List.map_map, decodeTriang] using hgen 18 (CatalogDegreeTable.faceWord t)

private lemma catalog_faces_valid (t : Fin 1249) :
    ((CatalogDegreeTable.faces t).map faceToFinset).Nodup ∧
    ∀ f ∈ CatalogDegreeTable.faces t, (faceToFinset f).card = 3 := by
  have hval := all_maps_valid 11 (by decide) (by decide) t.val t.isLt
  rw [level11_word_eq_catalog t] at hval
  simp only [checkFacesValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  have hlen : ((CatalogDegreeTable.faces t).map faceToFinset).length = 18 := by
    simp [CatalogDegreeTable.faces]
  have hdec_len : ∀ k w, (decodeFaces k w).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro w; simp [decodeFaces, ih]
  have hcard_tri : (decodeTriang 11 (CatalogDegreeTable.faceWord t)).card = 18 := by
    unfold decodeTriang listToTriang
    rw [show 2 * 11 - 4 = 18 from rfl]
    have hnodup_map : ((decodeFaces 18 (CatalogDegreeTable.faceWord t)).map (tripleToFinset 11)).Nodup := by
      rw [List.nodup_map_iff_inj_on hval.2]
      intro a ha b hb heq
      have ha' := hval.1 a ha; have hb' := hval.1 b hb
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
      simp only at ha' hb'
      rw [tripleToFinset, dif_pos (by omega : a1 < 11 ∧ a2 < 11 ∧ a3 < 11),
          tripleToFinset, dif_pos (by omega : b1 < 11 ∧ b2 < 11 ∧ b3 < 11)] at heq
      have h1 : (⟨a1, by omega⟩ : Fin 11) ∈ ({⟨b1, by omega⟩, ⟨b2, by omega⟩, ⟨b3, by omega⟩} : Finset (Fin 11)) := by
        rw [← heq]; simp
      have h2 : (⟨a2, by omega⟩ : Fin 11) ∈ ({⟨b1, by omega⟩, ⟨b2, by omega⟩, ⟨b3, by omega⟩} : Finset (Fin 11)) := by
        rw [← heq]; simp
      have h3 : (⟨a3, by omega⟩ : Fin 11) ∈ ({⟨b1, by omega⟩, ⟨b2, by omega⟩, ⟨b3, by omega⟩} : Finset (Fin 11)) := by
        rw [← heq]; simp
      have h1' : (⟨b1, by omega⟩ : Fin 11) ∈ ({⟨a1, by omega⟩, ⟨a2, by omega⟩, ⟨a3, by omega⟩} : Finset (Fin 11)) := by
        rw [heq]; simp
      have h3' : (⟨b3, by omega⟩ : Fin 11) ∈ ({⟨a1, by omega⟩, ⟨a2, by omega⟩, ⟨a3, by omega⟩} : Finset (Fin 11)) := by
        rw [heq]; simp
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at h1 h2 h3 h1' h3'
      have e1 : a1 = b1 := by omega
      have e3 : a3 = b3 := by omega
      have e2 : a2 = b2 := by omega
      rw [e1, e2, e3]
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, hdec_len]
  have hnodup : ((CatalogDegreeTable.faces t).map faceToFinset).Nodup := by
    have hcard_eq : ((CatalogDegreeTable.faces t).map faceToFinset).toFinset.card =
        ((CatalogDegreeTable.faces t).map faceToFinset).length := by
      have h1 := decodeFaces_eq_catalog_faces t
      rw [level11_word_eq_catalog t] at h1
      change (listToTriangulation (CatalogDegreeTable.faces t)).card = _
      rw [h1, hcard_tri, hlen]
    have hdedup : ((CatalogDegreeTable.faces t).map faceToFinset).dedup =
        (CatalogDegreeTable.faces t).map faceToFinset :=
      List.Sublist.eq_of_length (List.dedup_sublist _) (by rw [← List.card_toFinset, hcard_eq])
    exact hdedup ▸ List.nodup_dedup _
  refine ⟨hnodup, ?_⟩
  intro f hf
  have hmem : faceToFinset f ∈ decodeTriang 11 (CatalogDegreeTable.faceWord t) := by
    rw [← level11_word_eq_catalog t, ← decodeFaces_eq_catalog_faces t]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have hval' : checkFacesValid 11 (decodeFaces 18 (CatalogDegreeTable.faceWord t)) = true := by
    simpa [checkFacesValid, List.all_eq_true] using hval
  obtain ⟨⟨a, b, c⟩, ht, h1, h2, h3, hfeq⟩ := (mem_listToTriang_iff hval' _).mp hmem
  have hord := hval.1 (a, b, c) ht; simp only at hord
  rw [hfeq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)]

/-- **Track A Main Theorem (Catalog Completeness):**
Every 11-vertex face list `fs` satisfying `Triangulates p fs` matches one of the 1,249
catalogued triangulations `CatalogDegreeTable.faces t` via a single vertex permutation
`σ : Equiv.Perm (Fin 11)`. -/
theorem catalog_complete (p : Configuration 11) (fs : List ThreePhysicalGraphs.Face)
    (htri : Triangulates p fs) :
    ∃ (t : Fin 1249) (σ : Equiv.Perm (Fin 11)),
      Nonempty (FaceRelabel.Matches fs (CatalogDegreeTable.faces t) σ) := by
  obtain ⟨hsrc_nodup, hSphere⟩ := htri
  obtain ⟨cid, hcid, σ, hσ⟩ := catalog_induction 11 (by decide) (by decide) _ hSphere
  let t : Fin 1249 := ⟨cid, hcid⟩
  have hcat_eq : listToTriangulation (CatalogDegreeTable.faces t) =
      decodeTriang 11 (mapWord 11 cid) := decodeFaces_eq_catalog_faces t
  have ⟨hdst_nodup, hdst_card⟩ := catalog_faces_valid t
  refine ⟨t, σ, matches_of_relabel hsrc_nodup hdst_nodup hdst_card ?_⟩
  rw [hcat_eq, hσ]

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.catalog_induction
#print axioms Thomson.DelaunayHandoff.SphereTriang.catalog_complete
