import census_bridge.triangulation.TrackA.SplitSetup
import census_bridge.triangulation.TrackA.SplitCheckSound
import census_bridge.triangulation.TrackA.CertData.AllLevels
import Mathlib.Tactic

/-!
# Track A: Vertex-split inverse theorem (`step_catalog_covered`)

Proves that if `S : ContractibleSetup F v₀ a₀ b₀` (`4 ≤ m ≤ 10`) has its contracted
triangulation equal to a catalog map `decodeTriang m (mapWord m pid)`, then `F` is
isomorphic (`relabel`) to some catalog map `decodeTriang (m + 1) (mapWord (m + 1) cid)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset SplitCheck CertData

/-! ### 1. `pairIdx` injectivity and `orderedPairs` membership -/

lemma pairIdx_comm (x y : Nat) : pairIdx x y = pairIdx y x := by
  unfold pairIdx
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x
  · have : x = y := by omega
    subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private lemma pairIdx_choose2_step (b : Nat) :
    (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => simp
  | succ k =>
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have hev : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(2 * q + 1) * q, by ring⟩
      · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev
    have h1 : (k + 1) * k / 2 = t := by rw [ht]; omega
    have h2 : (k + 2) * (k + 1) / 2 = t + (k + 1) := by
      have : (k + 2) * (k + 1) = 2 * (t + (k + 1)) := by rw [h, ht]; ring
      rw [this]; omega
    simpa only [Nat.add_sub_cancel] using h2.trans (by rw [h1])

private lemma pairIdx_choose2_mono {b₁ b₂ : Nat} (h : b₁ ≤ b₂) :
    b₁ * (b₁ - 1) / 2 ≤ b₂ * (b₂ - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pairIdx_choose2_step]
    omega

lemma pairIdx_injective_lt {a₁ b₁ a₂ b₂ : Nat}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (heq : pairIdx a₁ b₁ = pairIdx a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pairIdx at heq
  rw [if_pos (Nat.le_of_lt h1), if_pos (Nat.le_of_lt h2)] at heq
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := pairIdx_choose2_mono (show b₁ + 1 ≤ b₂ by omega)
      simp only [Nat.add_sub_cancel, pairIdx_choose2_step] at hm
      omega
    · have hm := pairIdx_choose2_mono (show b₂ + 1 ≤ b₁ by omega)
      simp only [Nat.add_sub_cancel, pairIdx_choose2_step] at hm
      omega
  subst hb
  exact ⟨by omega, rfl⟩

lemma pairIdx_eq_iff {x₁ y₁ x₂ y₂ : Nat} (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) :
    pairIdx x₁ y₁ = pairIdx x₂ y₂ ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  constructor
  · intro heq
    rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2'
    · exact Or.inl (pairIdx_injective_lt h1' h2' heq)
    · rw [pairIdx_comm x₂ y₂] at heq
      have ⟨ha, hb⟩ := pairIdx_injective_lt h1' h2' heq
      exact Or.inr ⟨ha, hb⟩
    · rw [pairIdx_comm x₁ y₁] at heq
      have ⟨ha, hb⟩ := pairIdx_injective_lt h1' h2' heq
      exact Or.inr ⟨hb, ha⟩
    · rw [pairIdx_comm x₁ y₁, pairIdx_comm x₂ y₂] at heq
      have ⟨ha, hb⟩ := pairIdx_injective_lt h1' h2' heq
      exact Or.inl ⟨hb, ha⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pairIdx_comm _ _

lemma testBit_pairBit (x y k : Nat) :
    (pairBit x y).testBit k = decide (pairIdx x y = k) := by
  unfold pairBit
  simp only [Nat.testBit_shiftLeft]
  by_cases h : pairIdx x y = k
  · subst h; simp
  · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hle : pairIdx x y ≤ k
    · right
      rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · left; exact hle

/-- If `xs` is strictly sorted and `a ∈ xs`, `b ∈ xs`, `a < b`, then `(a, b) ∈ orderedPairs xs`. -/
lemma mem_orderedPairs_of_strictSorted :
    ∀ (xs : List Nat), isStrictSorted xs = true →
      ∀ a b, a ∈ xs → b ∈ xs → a < b → (a, b) ∈ orderedPairs xs
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hs, a, b, ha, hb, hab => by
    have htail : isStrictSorted xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [isStrictSorted, Bool.and_eq_true] at hs
        exact hs.2
    have hlt_all : ∀ z ∈ xs, x < z := by
      clear ha hb hab htail
      induction xs generalizing x with
      | nil => intro z hz; cases hz
      | cons y ys ih =>
        simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hs.1
        · exact lt_trans hs.1 (ih y hs.2 z hmem)
    simp only [orderedPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with rfl | ha'
    · left
      rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact ⟨b, hb', rfl⟩
    · right
      rcases List.mem_cons.mp hb with rfl | hb'
      · exfalso; have := hlt_all a ha'; omega
      · exact mem_orderedPairs_of_strictSorted xs htail a b ha' hb' hab

/-! ### 2. Bitmask ↔ `Triangulation` correspondence for valid face lists -/

lemma mem_listToTriang_iff {n : ℕ} {fs : List (Nat × Nat × Nat)}
    (hval : checkFacesValid n fs = true) (f : Finset (Fin n)) :
    f ∈ listToTriang n fs ↔
      ∃ t ∈ fs, ∃ (h1 : t.1 < n) (h2 : t.2.1 < n) (h3 : t.2.2 < n),
        f = {⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩} := by
  simp only [checkFacesValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hval
  simp only [listToTriang, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, ht, rfl⟩
    have htb := hval.1 (a, b, c) ht
    simp only at htb
    have h1 : a < n := by omega
    have h2 : b < n := by omega
    have h3 : c < n := by omega
    refine ⟨(a, b, c), ht, h1, h2, h3, ?_⟩
    simp [tripleToFinset, h1, h2, h3]
  · rintro ⟨t, ht, h1, h2, h3, rfl⟩
    exact ⟨t, ht, by simp [tripleToFinset, h1, h2, h3]⟩

/-- For two valid face lists `fs₁, fs₂` on `Fin n`, `facesMask fs₁ = facesMask fs₂` implies
`listToTriang n fs₁ = listToTriang n fs₂`. -/
theorem listToTriang_eq_of_facesMask_eq {n : ℕ} {fs₁ fs₂ : List (Nat × Nat × Nat)}
    (h1 : checkFacesValid n fs₁ = true) (h2 : checkFacesValid n fs₂ = true)
    (hmask : facesMask fs₁ = facesMask fs₂) :
    listToTriang n fs₁ = listToTriang n fs₂ := by
  have h1' := h1; have h2' := h2
  simp only [checkFacesValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1' h2'
  have h_subset : ∀ (fa fb : List (Nat × Nat × Nat)),
      (∀ t ∈ fa, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n) →
      (∀ t ∈ fb, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n) →
      facesMask fa = facesMask fb →
      ∀ t ∈ fa, t ∈ fb := by
    intro fa fb hva hvb hm t ht
    have ⟨hab, hbc, _⟩ := hva t ht
    have hsort : sort3 t.1 t.2.1 t.2.2 = (t.1, t.2.1, t.2.2) := by
      simp [sort3, Nat.le_of_lt hab, Nat.le_of_lt hbc]
    have hbit : (facesMask fa).testBit (triIdx t.1 t.2.1 t.2.2) = true := by
      rw [testBit_facesMask]
      exact ⟨t, ht, by rw [hsort]⟩
    rw [hm, testBit_facesMask] at hbit
    obtain ⟨t', ht', heq⟩ := hbit
    have ⟨hab', hbc', _⟩ := hvb t' ht'
    have hsort' : sort3 t'.1 t'.2.1 t'.2.2 = (t'.1, t'.2.1, t'.2.2) := by
      simp [sort3, Nat.le_of_lt hab', Nat.le_of_lt hbc']
    rw [hsort'] at heq
    have ⟨e1, e2, e3⟩ := triIdx_injective hab' hbc' hab hbc heq
    have : t' = t := by
      rcases t with ⟨a, b, c⟩; rcases t' with ⟨a', b', c'⟩
      simp only at e1 e2 e3; subst e1; subst e2; subst e3; rfl
    exact this ▸ ht'
  have h1v : ∀ t ∈ fs₁, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
    rintro ⟨a, b, c⟩ ht; have := h1'.1 (a, b, c) ht; simp only at this ⊢; omega
  have h2v : ∀ t ∈ fs₂, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
    rintro ⟨a, b, c⟩ ht; have := h2'.1 (a, b, c) ht; simp only at this ⊢; omega
  ext f
  simp only [listToTriang, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, h_subset fs₁ fs₂ h1v h2v hmask t ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, h_subset fs₂ fs₁ h2v h1v hmask.symm t ht, rfl⟩

/-! ### 3. Cycle rotation & arc-partition lemma -/

private lemma rotateTo_go_spec (a : Nat) (cyc : List Nat) :
    ∀ (acc xs : List Nat),
      a ∈ xs →
      ∃ pre suf : List Nat,
        xs = pre ++ a :: suf ∧
        rotateTo.go a cyc acc xs = a :: (suf ++ (pre.reverse ++ acc).reverse)
  | _, [], ha => by cases ha
  | acc, x :: xs, ha => by
    unfold rotateTo.go
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ite_true]
      exact ⟨[], xs, rfl, by simp⟩
    · simp only [beq_eq_false_iff_ne.mpr hxa, Bool.false_eq_true, ite_false]
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      obtain ⟨pre, suf, hxs, hgo⟩ := rotateTo_go_spec a cyc (x :: acc) xs ha'
      refine ⟨x :: pre, suf, by simp [hxs], ?_⟩
      rw [hgo]
      simp [List.reverse_cons, List.append_assoc]

lemma rotateTo_spec {a : Nat} {cyc : List Nat} (ha : a ∈ cyc) :
    ∃ pre suf : List Nat, cyc = pre ++ a :: suf ∧ rotateTo a cyc = a :: (suf ++ pre) := by
  obtain ⟨pre, suf, heq, hgo⟩ := rotateTo_go_spec a cyc [] cyc ha
  exact ⟨pre, suf, heq, by simpa [rotateTo] using hgo⟩

/-- Consecutive cyclic edge pairs of a list `l` (wrapping last to first). -/
def cyclicPairs : List Nat → List (Nat × Nat)
  | [] => []
  | first :: rest =>
    let rec go (prev : Nat) : List Nat → List (Nat × Nat)
      | [] => [(prev, first)]
      | x :: xs => (prev, x) :: go x xs
    go first rest

private lemma cycleEdgesMask_go_testBit (first : Nat) :
    ∀ (prev acc : Nat) (xs : List Nat) (k : Nat),
      (cycleEdgesMask.go first prev acc xs).testBit k =
        (acc.testBit k || (cyclicPairs.go first prev xs).any (fun p => pairIdx p.1 p.2 == k))
  | prev, acc, [], k => by
    simp only [cycleEdgesMask.go, cyclicPairs.go, List.any_cons, List.any_nil, Bool.or_false,
      Nat.testBit_or, testBit_pairBit]
    by_cases h : pairIdx prev first = k <;> simp [h]
  | prev, acc, x :: xs, k => by
    simp only [cycleEdgesMask.go, cyclicPairs.go, List.any_cons,
      cycleEdgesMask_go_testBit first x, Nat.testBit_or, testBit_pairBit]
    cases acc.testBit k <;> by_cases h : pairIdx prev x = k <;> simp [h]

lemma testBit_cycleEdgesMask (cyc : List Nat) (k : Nat) :
    (cycleEdgesMask cyc).testBit k = true ↔
      ∃ p ∈ cyclicPairs cyc, pairIdx p.1 p.2 = k := by
  cases cyc with
  | nil => simp [cycleEdgesMask, cyclicPairs]
  | cons first rest =>
    simp only [cycleEdgesMask, cyclicPairs, cycleEdgesMask_go_testBit,
      Nat.zero_testBit, Bool.false_or, List.any_eq_true, beq_iff_eq]

private lemma cyclicPairs_go_append (first : Nat) :
    ∀ (prev : Nat) (xs ys : List Nat),
      cyclicPairs.go first prev (xs ++ ys) =
        match xs with
        | [] => cyclicPairs.go first prev ys
        | x :: xs' => (prev, x) :: cyclicPairs.go first x (xs' ++ ys)
  | _, [], _ => rfl
  | _, _ :: _, _ => rfl

/-- Rotating a cycle preserves the set of consecutive cyclic pairs. -/
lemma mem_cyclicPairs_rotateTo {a : Nat} {cyc : List Nat} (ha : a ∈ cyc) (p : Nat × Nat) :
    p ∈ cyclicPairs (rotateTo a cyc) ↔ p ∈ cyclicPairs cyc := by
  obtain ⟨pre, suf, hcyc, hrot⟩ := rotateTo_spec ha
  rw [hrot, hcyc]
  -- Helper: `cyclicPairs.go h prev (l₁ ++ x :: l₂)` splits at `x`.
  have hsplit : ∀ (h prev x : Nat) (l₁ l₂ : List Nat),
      (∀ q, q ∈ cyclicPairs.go h prev (l₁ ++ x :: l₂) ↔
        q ∈ (match l₁ with | [] => [(prev, x)] | y :: ys => (prev, y) :: cyclicPairs.go x y ys) ∨
        q ∈ cyclicPairs.go h x l₂) := by
    intro h prev x l₁
    induction l₁ generalizing prev with
    | nil =>
      intro l₂ q
      simp [cyclicPairs.go]
    | cons y ys ih =>
      intro l₂ q
      simp only [List.cons_append, cyclicPairs.go, List.mem_cons]
      have hsub := ih y l₂ q
      cases ys with
      | nil => simp [cyclicPairs.go] at hsub ⊢; tauto
      | cons z zs => simp only [cyclicPairs.go, List.mem_cons] at hsub ⊢; tauto
  cases pre with
  | nil => simp
  | cons h pre' =>
    simp only [List.cons_append, cyclicPairs]
    have h1 := hsplit h h a pre' suf p
    have h2 := hsplit a a h suf pre' p
    rw [h1, h2]
    cases pre' with
    | nil =>
      cases suf with
      | nil => simp [cyclicPairs.go]; tauto
      | cons s ss => simp [cyclicPairs.go]; tauto
    | cons y ys =>
      cases suf with
      | nil => simp [cyclicPairs.go]; tauto
      | cons s ss => simp only [cyclicPairs.go, List.mem_cons]; tauto

/-- Exact specification of `arcEdgeMasks` on a rotated cycle `a :: (mid1 ++ b :: mid2)`:
`fwd` is the bitmask of the forward arc `a → ... → b`, `allE` is the bitmask of all cycle edges,
and `allE ^^^ fwd` is the bitmask of the complementary arc `b → ... → a`. -/
lemma arcEdgeMasks_split_arcs {a b : Nat} {mid1 mid2 : List Nat}
    (hb_not_mid1 : b ∉ mid1) :
    let rot := a :: (mid1 ++ b :: mid2)
    let fwdList := cyclicPairs.go b a mid1
    let bwdList := cyclicPairs.go a b mid2
    let (fwd, allE) := arcEdgeMasks rot a b
    (∀ k, fwd.testBit k = fwdList.any (fun p => pairIdx p.1 p.2 == k)) ∧
    (∀ k, allE.testBit k = (fwdList.any (fun p => pairIdx p.1 p.2 == k) ||
                            bwdList.any (fun p => pairIdx p.1 p.2 == k))) := by
  -- Helper for `inArc = false` (after passing `b`): `fwd` stays fixed, `allE` collects `cyclicPairs.go a x xs`.
  have hfalse : ∀ (fwd allE x : Nat) (xs : List Nat),
      let r := arcEdgeMasks.go a b false fwd allE (x :: xs)
      r.1 = fwd ∧ ∀ k, r.2.testBit k = (allE.testBit k || (cyclicPairs.go a x xs).any (fun p => pairIdx p.1 p.2 == k)) := by
    intro fwd allE x xs
    induction xs generalizing allE x with
    | nil =>
      refine ⟨rfl, fun k => ?_⟩
      simp only [arcEdgeMasks.go, cyclicPairs.go, List.any_cons, List.any_nil, Bool.or_false,
        Nat.testBit_or, testBit_pairBit]
      by_cases h : pairIdx x a = k <;> simp [h]
    | cons y ys ih =>
      simp only [arcEdgeMasks.go, Bool.false_and, Bool.false_eq_true, ite_false]
      have hrec := ih (allE ||| pairBit x y) y
      refine ⟨hrec.1, fun k => ?_⟩
      rw [hrec.2 k, cyclicPairs.go, List.any_cons, Nat.testBit_or, testBit_pairBit]
      cases allE.testBit k <;> by_cases h : pairIdx x y = k <;> simp [h]
  -- Helper for `inArc = true` on `x :: (l ++ b :: mid2)` with `b ∉ l`:
  have htrue : ∀ (fwd allE x : Nat) (l : List Nat), b ∉ l →
      let r := arcEdgeMasks.go a b true fwd allE (x :: (l ++ b :: mid2))
      (∀ k, r.1.testBit k = (fwd.testBit k || (cyclicPairs.go b x l).any (fun p => pairIdx p.1 p.2 == k))) ∧
      (∀ k, r.2.testBit k = (allE.testBit k ||
        (cyclicPairs.go b x l).any (fun p => pairIdx p.1 p.2 == k) ||
        (cyclicPairs.go a b mid2).any (fun p => pairIdx p.1 p.2 == k))) := by
    intro fwd allE x l
    induction l generalizing fwd allE x with
    | nil =>
      intro _
      simp only [List.nil_append, arcEdgeMasks.go, Bool.true_and, beq_self_eq_true, ite_true]
      have hf := hfalse (fwd ||| pairBit x b) (allE ||| pairBit x b) b mid2
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [hf.1, cyclicPairs.go, List.any_cons, List.any_nil, Bool.or_false,
          Nat.testBit_or, testBit_pairBit]
        by_cases h : pairIdx x b = k <;> simp [h]
      · rw [hf.2 k, cyclicPairs.go, List.any_cons, List.any_nil, Bool.or_false,
          Nat.testBit_or, testBit_pairBit]
        by_cases h : pairIdx x b = k
        · simp [h]
        · simp [h, beq_eq_false_iff_ne.mpr h]
    | cons y ys ih =>
      intro hnot
      have hyb : y ≠ b := fun h => hnot (List.mem_cons_of_mem _ (by cases h; exact False.elim (hnot (List.mem_cons_self ..))))
      have hnot' : b ∉ ys := fun h => hnot (List.mem_cons_of_mem _ h)
      simp only [List.cons_append, arcEdgeMasks.go, Bool.true_and,
        beq_eq_false_iff_ne.mpr hyb, Bool.false_eq_true, ite_true, ite_false]
      have hrec := ih (fwd ||| pairBit x y) (allE ||| pairBit x y) y hnot'
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [hrec.1 k, cyclicPairs.go, List.any_cons, Nat.testBit_or, testBit_pairBit]
        cases fwd.testBit k <;> by_cases h : pairIdx x y = k <;> simp [h]
      · rw [hrec.2 k, cyclicPairs.go, List.any_cons, Nat.testBit_or, testBit_pairBit]
        cases allE.testBit k <;> by_cases h : pairIdx x y = k
        · simp [h]
        · simp [h, beq_eq_false_iff_ne.mpr h]
        · simp [h]
        · simp [h, beq_eq_false_iff_ne.mpr h]
  -- `rotateTo a (a :: ...)` is `a :: ...`!
  have hrot_id : rotateTo a (a :: (mid1 ++ b :: mid2)) = a :: (mid1 ++ b :: mid2) := by
    simp [rotateTo, rotateTo.go]
  dsimp only [arcEdgeMasks]
  rw [hrot_id]
  have h := htrue 0 0 a mid1 hb_not_mid1
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simpa using h.1 k
  · simpa using h.2 k

end Thomson.DelaunayHandoff.SphereTriang
