import IntervalJetSoundD

/-!
# Interval jets, soundness part E: meaning of the matrix checks

Real matrices are indexed by natural numbers below `N`; `matR R i j` is the
real number represented by the fixed-point entry `matZ R i j`.

* `contraction_sound` : meaning of `checkContraction`;
* `shift_sound`       : meaning of `checkShift`;
* `mem_congEntry`     : `congEntry` encloses the congruence `Uᵀ H U`;
* `var_sound`         : meaning of `checkVar`;
* `margins_sound`     : meaning of `checkMargins`;
* `frob_sound`        : meaning of `checkFrob`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section
open Finset

theorem mem_sumRange {x : ℕ → ℝ} {f : ℕ → I} :
    ∀ N : ℕ, (∀ k, k < N → mem (x k) (f k)) → mem (∑ k ∈ range N, x k) (sumRange N f)
  | 0, _ => by
      rw [Finset.sum_range_zero]
      exact mem_zero
  | n + 1, h => by
      rw [Finset.sum_range_succ]
      exact mem_add (mem_sumRange n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem sumRangeInt_cast (f : ℕ → ℤ) :
    ∀ N : ℕ, ((sumRangeInt N f : ℤ) : ℝ) = ∑ k ∈ range N, (f k : ℝ)
  | 0 => by simp [sumRangeInt]
  | n + 1 => by
      rw [Finset.sum_range_succ, ← sumRangeInt_cast f n]
      simp [sumRangeInt]

theorem allRange_spec {p : ℕ → Bool} :
    ∀ N : ℕ, allRange N p = true → ∀ i, i < N → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
      simp only [allRange, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact allRange_spec n h.1 i h1
      · rw [h1]
        exact h.2

theorem abs_le_absUpper {x : ℝ} {a : I} (h : mem x a) :
    |x| * (S : ℝ) ≤ (a.absUpper : ℝ) := by
  have hS := S_real_pos
  obtain ⟨h1, h2⟩ := h
  have e : |x| * (S : ℝ) = |x * (S : ℝ)| := by rw [abs_mul, abs_of_pos hS]
  simp only [I.absUpper]
  push_cast
  rw [e, abs_le]
  constructor
  · have := le_max_left (-(a.lo : ℝ)) (a.hi : ℝ)
    linarith
  · have := le_max_right (-(a.lo : ℝ)) (a.hi : ℝ)
    linarith

theorem mem_delta (i j : ℕ) :
    mem (if i = j then (1 : ℝ) else 0) (bif i == j then I.one else I.zero) := by
  by_cases h : i = j
  · have hb : (i == j) = true := by simpa using h
    rw [if_pos h, hb]
    exact mem_one
  · have hb : (i == j) = false := by simpa using h
    rw [if_neg h, hb]
    exact mem_zero

/-- The real number represented by a fixed-point matrix entry. -/
def matR (R : List (List Int)) (i j : ℕ) : ℝ := (matZ R i j : ℝ) / (S : ℝ)

theorem contraction_sound {N : ℕ} {R : List (List Int)} {H : List (List I)} {K : Int}
    (hc : checkContraction N R H K = true) (Hr : ℕ → ℕ → ℝ)
    (hH : ∀ k j, k < N → j < N → mem (Hr k j) (matI H k j)) (i : ℕ) (hi : i < N) :
    ∑ j ∈ range N, |(if i = j then (1 : ℝ) else 0) - ∑ k ∈ range N, matR R i k * Hr k j|
      ≤ (K : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have h1 := allRange_spec N hc i hi
  simp only [decide_eq_true_eq] at h1
  have h2 : (∑ j ∈ range N, ((newtonEntry N R H i j).absUpper : ℝ)) ≤ (K : ℝ) :=
    le_of_eq_of_le (sumRangeInt_cast _ N).symm (by exact_mod_cast h1)
  have h3 : ∀ j, j ∈ range N →
      |(if i = j then (1 : ℝ) else 0) - ∑ k ∈ range N, matR R i k * Hr k j| * (S : ℝ)
        ≤ ((newtonEntry N R H i j).absUpper : ℝ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply abs_le_absUpper
    exact mem_sub (mem_delta i j)
      (mem_sumRange N (fun k hk => mem_scale (matZ R i k) (hH k j hk hj')))
  rw [le_div_iff₀ hS, Finset.sum_mul]
  exact le_trans (Finset.sum_le_sum h3) h2

theorem shift_sound {N : ℕ} {R : List (List Int)} {G : List I} {eta : Int}
    (hc : checkShift N R G eta = true) (g : ℕ → ℝ)
    (hg : ∀ j, j < N → mem (g j) (nth I.zero G j)) (i : ℕ) (hi : i < N) :
    |∑ j ∈ range N, matR R i j * g j| ≤ (eta : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have h1 := allRange_spec N hc i hi
  simp only [decide_eq_true_eq] at h1
  have h2 := abs_le_absUpper
    (mem_sumRange N (fun j hj => mem_scale (matZ R i j) (hg j hj)))
  rw [le_div_iff₀ hS]
  exact le_trans h2 (by exact_mod_cast h1)

/-- The real congruence entry `(Uᵀ H U)_ij`. -/
def congR (N : ℕ) (U : List (List Int)) (Hr : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ a ∈ range N, matR U a i * ∑ b ∈ range N, matR U b j * Hr a b

theorem mem_congEntry {N : ℕ} {U : List (List Int)} {H : List (List I)} (Hr : ℕ → ℕ → ℝ)
    (hH : ∀ a b, a < N → b < N → mem (Hr a b) (matI H a b)) {i j : ℕ} (hi : i < N)
    (hj : j < N) : mem (congR N U Hr i j) (congEntry N U H i j) := by
  unfold congEntry congOfP congR
  apply mem_sumRange
  intro a ha
  have e : matI (congP N U H) a j
      = sumRange N (fun b => I.scale (matZ U b j) (matI H a b)) := by
    simp only [matI, congP]
    rw [nth_tab _ _ _ _ ha, nth_tab _ _ _ _ hj]
  rw [e]
  exact mem_scale (matZ U a i)
    (mem_sumRange N (fun b hb => mem_scale (matZ U b j) (hH a b ha hb)))

theorem var_sound {N : ℕ} {U : List (List Int)} {T : List (List I)} {W : List (List Int)}
    (hc : checkVar N U T W = true) (Tr : ℕ → ℕ → ℝ)
    (hT : ∀ a b, a < N → b < N → mem (Tr a b) (matI T a b)) {i j : ℕ} (hi : i < N)
    (hj : j < N) : |congR N U Tr i j| ≤ (matZ W i j : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have h0 := allRange_spec N hc i hi
  have h1 := allRange_spec N h0 j hj
  simp only [decide_eq_true_eq] at h1
  have h2 := abs_le_absUpper (mem_congEntry Tr hT hi hj (U := U))
  rw [le_div_iff₀ hS]
  exact le_trans h2 (by exact_mod_cast h1)

theorem margins_sound {N : ℕ} {U : List (List Int)} {Hc : List (List I)}
    {Ws : List (List (List Int))} {rnum rden m : Int}
    (hc : checkMargins N U Hc Ws rnum rden m = true) (hden : 0 < rden)
    (c : ℕ → ℕ → ℝ) (hcij : ∀ i j, i < N → j < N → mem (c i j) (congEntry N U Hc i j))
    (i : ℕ) (hi : i < N) :
    (m : ℝ) / (S : ℝ) + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i i : ℝ) / (S : ℝ))
      + ∑ j ∈ range N, (if j = i then (0 : ℝ) else
          |c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ)))
      ≤ c i i := by
  have hS := S_real_pos
  have hS0 := hS.ne'
  have hd : (0 : ℝ) < (rden : ℝ) := by exact_mod_cast hden
  have hd0 := hd.ne'
  have hSd : (0 : ℝ) < (S : ℝ) * (rden : ℝ) := mul_pos hS hd
  have h1 := allRange_spec N hc i hi
  simp only [decide_eq_true_eq] at h1
  have key : ∀ j, j ∈ range N →
      (if j = i then (0 : ℝ) else
          |c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ)))
        * ((S : ℝ) * (rden : ℝ))
      ≤ (((bif j == i then 0 else
          (congEntry N U Hc i j).absUpper * rden + rnum * varSum N Ws i j : ℤ)) : ℝ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hji : j = i
    · have hb : (j == i) = true := by simpa using hji
      rw [if_pos hji, hb]
      simp
    · have hb : (j == i) = false := by simpa using hji
      rw [if_neg hji, hb]
      have ha := abs_le_absUpper (hcij i j hi hj')
      have e : (|c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ)))
            * ((S : ℝ) * (rden : ℝ))
          = |c i j| * (S : ℝ) * (rden : ℝ) + (rnum : ℝ) * (varSum N Ws i j : ℝ) := by
        field_simp
      rw [e]
      simp only [cond_false]
      push_cast
      have := mul_le_mul_of_nonneg_right ha hd.le
      linarith
  have hsum : (∑ j ∈ range N, (if j = i then (0 : ℝ) else
          |c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ))))
        * ((S : ℝ) * (rden : ℝ))
      ≤ ((sumRangeInt N (fun j => bif j == i then 0 else
          (congEntry N U Hc i j).absUpper * rden + rnum * varSum N Ws i j) : ℤ) : ℝ) := by
    rw [Finset.sum_mul, sumRangeInt_cast]
    exact Finset.sum_le_sum key
  have hlo : ((congEntry N U Hc i i).lo : ℝ) ≤ c i i * (S : ℝ) := (hcij i i hi hi).1
  have h1' := (Int.cast_le (R := ℝ)).mpr h1
  push_cast at h1'
  have hlo' := mul_le_mul_of_nonneg_right hlo hd.le
  apply le_of_mul_le_mul_right _ hSd
  have e2 : ((m : ℝ) / (S : ℝ) + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i i : ℝ) / (S : ℝ))
        + ∑ j ∈ range N, (if j = i then (0 : ℝ) else
          |c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ))))
        * ((S : ℝ) * (rden : ℝ))
      = (m : ℝ) * (rden : ℝ) + (rnum : ℝ) * (varSum N Ws i i : ℝ)
        + (∑ j ∈ range N, (if j = i then (0 : ℝ) else
          |c i j| + (rnum : ℝ) / (rden : ℝ) * ((varSum N Ws i j : ℝ) / (S : ℝ))))
          * ((S : ℝ) * (rden : ℝ)) := by
    field_simp
  rw [e2]
  linarith

theorem frob_sound {N : ℕ} {U : List (List Int)} {F : Int} (hc : checkFrob N U F = true) :
    ∑ i ∈ range N, ∑ j ∈ range N, (matR U i j) ^ 2 ≤ (F : ℝ) / (S : ℝ) := by
  have hS := S_real_pos
  have hS0 := hS.ne'
  simp only [checkFrob, decide_eq_true_eq] at hc
  have h1 := (Int.cast_le (R := ℝ)).mpr hc
  rw [sumRangeInt_cast] at h1
  have h2 : ∀ i, ((sumRangeInt N (fun j => matZ U i j * matZ U i j) : ℤ) : ℝ)
      = ∑ j ∈ range N, (matZ U i j : ℝ) * (matZ U i j : ℝ) := by
    intro i
    rw [sumRangeInt_cast]
    exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
  simp only [h2] at h1
  push_cast at h1
  have e : ∑ i ∈ range N, ∑ j ∈ range N, (matR U i j) ^ 2
      = (∑ i ∈ range N, ∑ j ∈ range N, (matZ U i j : ℝ) * (matZ U i j : ℝ))
        / ((S : ℝ) * (S : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [matR]
    field_simp
  rw [e, div_le_div_iff₀ (mul_pos hS hS) hS]
  nlinarith

end

end IJet

#print axioms IJet.contraction_sound
#print axioms IJet.shift_sound
#print axioms IJet.var_sound
#print axioms IJet.margins_sound
#print axioms IJet.frob_sound
