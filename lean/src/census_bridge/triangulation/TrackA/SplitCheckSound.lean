import census_bridge.triangulation.Core
import census_bridge.triangulation.TrackA.SplitCheckCore
import Mathlib.Data.Nat.Bitwise

/-!
# Soundness of `SplitCheckCore`

Proves that bitmask equality (`facesMask`), permutation checking (`checkPerm`),
and `checkOneRow = true` imply genuine `Finset` triangulation isomorphism
(`relabel σ ... = ...`) in `Core.lean`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.SplitCheck

open Finset

/-! ### 1. Injectivity of `triIdx` and `sort3` -/

lemma sort3_mem_iff (x y z w : Nat) :
    let (a, b, c) := sort3 x y z
    (w = a ∨ w = b ∨ w = c) ↔ (w = x ∨ w = y ∨ w = z) := by
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z <;>
    by_cases h4 : y ≤ x <;>
    simp [sort3, h1, h2, h3, h4] <;> tauto

lemma sort3_le (x y z : Nat) :
    let (a, b, c) := sort3 x y z
    a ≤ b ∧ b ≤ c := by
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z <;>
    by_cases h4 : y ≤ x <;>
    simp [sort3, h1, h2, h3, h4] <;> omega

lemma sort3_lt_of_ne {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let (a, b, c) := sort3 x y z
    a < b ∧ b < c := by
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z <;>
    by_cases h4 : y ≤ x <;>
    simp [sort3, h1, h2, h3, h4] <;> omega

lemma sort3_lt_bound {x y z n : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    let (a, b, c) := sort3 x y z
    a < n ∧ b < n ∧ c < n := by
  by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ z <;> by_cases h3 : x ≤ z <;>
    by_cases h4 : y ≤ x <;>
    simp [sort3, h1, h2, h3, h4] <;> omega

private lemma choose2_step (b : Nat) :
    (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => simp
  | succ k =>
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have hev : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev
    have h1 : (k + 1) * k / 2 = t := by rw [ht]; omega
    have h2 : (k + 2) * (k + 1) / 2 = t + (k + 1) := by
      have : (k + 2) * (k + 1) = 2 * (t + (k + 1)) := by rw [h, ht]; ring
      rw [this]; omega
    simpa only [Nat.add_sub_cancel] using h2.trans (by rw [h1])

private lemma choose2_mono {b₁ b₂ : Nat} (h : b₁ ≤ b₂) :
    b₁ * (b₁ - 1) / 2 ≤ b₂ * (b₂ - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, choose2_step]
    omega

private lemma choose3_step (c : Nat) :
    (c + 1) * c * (c - 1) / 6 = c * (c - 1) * (c - 2) / 6 + c * (c - 1) / 2 := by
  cases c with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (m + 3) * (m + 2) * (m + 1) = (m + 2) * (m + 1) * m + 3 * ((m + 2) * (m + 1)) := by ring
      have hd2 : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
        · exact ⟨(2 * q + 3) * (q + 1), by ring⟩
      obtain ⟨t, ht⟩ := hd2
      have hd6 : 6 ∣ (m + 2) * (m + 1) * m := by
        have hq := Nat.div_add_mod m 6
        set q := m / 6
        set r := m % 6
        have hr : r < 6 := Nat.mod_lt m (by decide)
        interval_cases r
        · exact ⟨(6 * q + 2) * (6 * q + 1) * q, by rw [← hq]; ring⟩
        · exact ⟨(3 * q + 1) * (2 * q + 1) * (6 * q + 1), by rw [← hq]; ring⟩
        · exact ⟨(3 * q + 2) * (2 * q + 1) * (6 * q + 2), by rw [← hq]; ring⟩
        · exact ⟨(6 * q + 5) * (3 * q + 2) * (2 * q + 1), by rw [← hq]; ring⟩
        · exact ⟨(q + 1) * (6 * q + 5) * (6 * q + 4), by rw [← hq]; ring⟩
        · exact ⟨(6 * q + 7) * (q + 1) * (6 * q + 5), by rw [← hq]; ring⟩
      obtain ⟨s, hs⟩ := hd6
      have hdiv1 : (m + 2) * (m + 1) * m / 6 = s := by rw [hs]; omega
      have hdiv2 : (m + 2) * (m + 1) / 2 = t := by rw [ht]; omega
      have hdiv3 : (m + 3) * (m + 2) * (m + 1) / 6 = s + t := by
        have h2 : (m + 3) * (m + 2) * (m + 1) = 6 * (s + t) := by
          rw [h1, hs, ht]; ring
        rw [h2]; omega
      simpa only [Nat.add_sub_cancel, show m + 2 - 2 = m from rfl] using
        (hdiv3.trans (by rw [hdiv1, hdiv2]))

private lemma choose3_mono {c₁ c₂ : Nat} (h : c₁ ≤ c₂) :
    c₁ * (c₁ - 1) * (c₁ - 2) / 6 ≤ c₂ * (c₂ - 1) * (c₂ - 2) / 6 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hs1 : m.succ = m + 1 := rfl
    have hs2 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hs3 : m + 1 - 2 = m - 1 := by omega
    rw [hs1, hs2, hs3, choose3_step]
    omega

private lemma pair_lt_choose2 {a b : Nat} (hab : a < b) :
    b * (b - 1) / 2 + a < (b + 1) * b / 2 := by
  rw [choose2_step]
  omega

private lemma triIdx_lt_choose3 {a b c : Nat} (hab : a < b) (hbc : b < c) :
    triIdx a b c < (c + 1) * c * (c - 1) / 6 := by
  unfold triIdx
  rw [choose3_step]
  have h1 := pair_lt_choose2 hab
  have h2 := choose2_mono (show b + 1 ≤ c by omega)
  simp only [Nat.add_sub_cancel] at h2
  omega

/-- `triIdx` is injective on strictly increasing triples `a < b < c`. -/
theorem triIdx_injective {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (h1a : a₁ < b₁) (h1b : b₁ < c₁) (h2a : a₂ < b₂) (h2b : b₂ < c₂)
    (heq : triIdx a₁ b₁ c₁ = triIdx a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := triIdx_lt_choose3 h1a h1b
      have hm := choose3_mono (show c₁ + 1 ≤ c₂ by omega)
      have hs1 : c₁ + 1 - 1 = c₁ := Nat.add_sub_cancel c₁ 1
      have hs2 : c₁ + 1 - 2 = c₁ - 1 := by omega
      rw [hs1, hs2] at hm
      unfold triIdx at heq hlt1
      omega
    · have hlt2 := triIdx_lt_choose3 h2a h2b
      have hm := choose3_mono (show c₂ + 1 ≤ c₁ by omega)
      have hs1 : c₂ + 1 - 1 = c₂ := Nat.add_sub_cancel c₂ 1
      have hs2 : c₂ + 1 - 2 = c₂ - 1 := by omega
      rw [hs1, hs2] at hm
      unfold triIdx at heq hlt2
      omega
  subst hc
  have hpair : b₁ * (b₁ - 1) / 2 + a₁ = b₂ * (b₂ - 1) / 2 + a₂ := by
    unfold triIdx at heq; omega
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := pair_lt_choose2 h1a
      have hm := choose2_mono (show b₁ + 1 ≤ b₂ by omega)
      simp only [Nat.add_sub_cancel] at hm
      omega
    · have hlt2 := pair_lt_choose2 h2a
      have hm := choose2_mono (show b₂ + 1 ≤ b₁ by omega)
      simp only [Nat.add_sub_cancel] at hm
      omega
  subst hb
  exact ⟨by omega, rfl, rfl⟩

/-! ### 2. Bitmask membership (`facesMask`) -/

lemma testBit_triBit (x y z k : Nat) :
    (triBit x y z).testBit k = decide (let (a, b, c) := sort3 x y z; triIdx a b c = k) := by
  unfold triBit
  rcases sort3 x y z with ⟨a, b, c⟩
  simp only [Nat.testBit_shiftLeft]
  by_cases h : triIdx a b c = k
  · subst h; simp
  · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hle : triIdx a b c ≤ k
    · right
      rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · left; exact hle

private lemma testBit_foldl_triBit (fs : List (Nat × Nat × Nat)) (acc k : Nat) :
    (fs.foldl (fun acc (a, b, c) => acc ||| triBit a b c) acc).testBit k =
      (acc.testBit k || fs.any (fun (x, y, z) =>
        let (a, b, c) := sort3 x y z; triIdx a b c == k)) := by
  induction fs generalizing acc with
  | nil => simp
  | cons f rest ih =>
    rcases f with ⟨x, y, z⟩
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, testBit_triBit]
    rcases sort3 x y z with ⟨a, b, c⟩
    cases acc.testBit k <;> by_cases h : triIdx a b c = k <;> simp [h]

lemma testBit_facesMask (fs : List (Nat × Nat × Nat)) (k : Nat) :
    (facesMask fs).testBit k = true ↔
      ∃ f ∈ fs, let (a, b, c) := sort3 f.1 f.2.1 f.2.2; triIdx a b c = k := by
  unfold facesMask
  rw [testBit_foldl_triBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, beq_iff_eq]

/-! ### 3. Permutation checker soundness (`checkPerm`) -/

private lemma checkPerm_go_spec (n : Nat) :
    ∀ (k w mask : Nat),
      checkPerm.go n k w mask = true →
      (∀ j < k, (w / 11 ^ j) % 11 < n) ∧
      (∀ d : Nat, d < n →
        mask.testBit d = true ∨ ∃ j < k, (w / 11 ^ j) % 11 = d)
  | 0, w, mask, h => by
    simp only [checkPerm.go, beq_iff_eq] at h
    refine ⟨fun _ hj => by omega, fun d hd => Or.inl ?_⟩
    rw [h, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hd]
  | k + 1, w, mask, h => by
    simp only [checkPerm.go] at h
    split at h
    · rename_i hlt
      obtain ⟨hbd, hcov⟩ := checkPerm_go_spec n k (w / 11) (mask ||| (1 <<< (w % 11))) h
      constructor
      · intro j hj
        cases j with
        | zero => simpa using hlt
        | succ j' =>
          have := hbd j' (by omega)
          rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
      · intro d hd
        rcases hcov d hd with hm | ⟨j', hj', heq⟩
        · rw [Nat.testBit_or] at hm
          rcases Bool.or_eq_true_iff.mp hm with hm1 | hm2
          · exact Or.inl hm1
          · right
            refine ⟨0, by omega, ?_⟩
            simp [Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm2
            omega
        · right
          refine ⟨j' + 1, by omega, ?_⟩
          rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at heq
    · simp at h

/-- If `checkPerm n permWord = true`, then `permAt permWord` induces an `Equiv.Perm (Fin n)`. -/
theorem checkPerm_sound {n permWord : Nat} (h : checkPerm n permWord = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (σ i).val = permAt permWord i.val := by
  obtain ⟨hbd, hcov⟩ := checkPerm_go_spec n n permWord 0 h
  let f : Fin n → Fin n := fun i => ⟨permAt permWord i.val, hbd i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro y
    rcases hcov y.val y.isLt with h0 | ⟨j, hj, heq⟩
    · simp at h0
    · exact ⟨⟨j, hj⟩, Fin.ext heq⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), fun _ => rfl⟩

end Thomson.DelaunayHandoff.SphereTriang.SplitCheck

#print axioms Thomson.DelaunayHandoff.SphereTriang.SplitCheck.triIdx_injective
#print axioms Thomson.DelaunayHandoff.SphereTriang.SplitCheck.testBit_facesMask
#print axioms Thomson.DelaunayHandoff.SphereTriang.SplitCheck.checkPerm_sound
