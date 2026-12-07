import Mathlib

/-!
# Taylor expansion of the pair dot product along a chart ray, with remainder

Step (2) of the shell argument, analytic core.  Two points move on great circles,
`x(r) = a cos(αr) + v̂₁ sin(αr)`, `y(r) = b cos(βr) + v̂₂ sin(βr)`.  Their dot product
`A = x·y`, together with `B = x'·y`, `C = x·y'`, `D = x'·y'`, satisfies the linear system

  `A' = B + C`,  `B' = -α² A + D`,  `C' = -β² A + D`,  `D' = -α² C - β² B`,

and `|A| ≤ 1`, `|B| ≤ α`, `|C| ≤ β`, `|D| ≤ αβ`.  This file proves, from these facts alone, that
the Taylor polynomial whose coefficients come from the same recursion (no square roots, no
trigonometric functions) approximates `A` with error at most `((α+β) r)^N / N!`.

No numerical certificate is used.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace PairDot

/-- Partial sum `Σ_{k<N} c_k s^k / k!`. -/
noncomputable def T (c : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, c k * s ^ k / (k.factorial : ℝ)

theorem T_succ (c : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    T c (N + 1) s = T c N s + c N * s ^ N / (N.factorial : ℝ) := by
  unfold T
  rw [Finset.sum_range_succ]

theorem T_zero_arg (c : ℕ → ℝ) (N : ℕ) : T c (N + 1) 0 = c 0 := by
  induction N with
  | zero => simp [T]
  | succ n ih =>
    rw [T_succ, ih]
    simp

theorem T_lin (a b : ℕ → ℝ) (p q : ℝ) (N : ℕ) (s : ℝ) :
    T (fun k => p * a k + q * b k) N s = p * T a N s + q * T b N s := by
  unfold T
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem term_deriv (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (c * s ^ n / (n.factorial : ℝ)) s := by
  have h := ((hasDerivAt_pow (n + 1) s).const_mul c).div_const ((n + 1).factorial : ℝ)
  have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hne1 : (n.factorial : ℝ) ≠ 0 := ne_of_gt hpos
  have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
  refine h.congr_deriv ?_
  rw [hf]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

theorem T_hasDeriv (c : ℕ → ℝ) (N : ℕ) :
    ∀ s : ℝ, HasDerivAt (T c (N + 1)) (T (fun k => c (k + 1)) N s) s := by
  induction N with
  | zero =>
    intro s
    have e : T c 1 = fun _ => c 0 := by
      funext x
      simp [T]
    rw [e]
    simpa [T] using hasDerivAt_const s (c 0)
  | succ n ih =>
    intro s
    have h3 := (ih s).add (term_deriv (c (n + 1)) n s)
    have e : T c (n + 1 + 1)
        = fun x => T c (n + 1) x + c (n + 1) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext x
      exact T_succ c (n + 1) x
    rw [e, T_succ (fun k => c (k + 1)) n s]
    exact h3

/-- One integration step: a function that vanishes at `0` and whose derivative is bounded
by `K s^n / n!` is bounded by `K s^(n+1) / (n+1)!`. -/
theorem remainder_step {h h' : ℝ → ℝ} {K r : ℝ} {n : ℕ}
    (h0 : h 0 = 0) (hd : ∀ s, HasDerivAt h (h' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) r, |h' s| ≤ K * s ^ n / (n.factorial : ℝ)) :
    ∀ s ∈ Set.Icc (0 : ℝ) r, |h s| ≤ K * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro s hs
  have hr : (0 : ℝ) ≤ r := le_trans hs.1 hs.2
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) r := ⟨le_refl 0, hr⟩
  have hB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => K * x ^ (n + 1) / ((n + 1).factorial : ℝ))
      (K * x ^ n / (n.factorial : ℝ)) x := fun x => term_deriv K n x
  have hB0 : K * (0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) = 0 := by simp
  -- upper bound: B - h is nondecreasing
  have up : h s ≤ K * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => K * x ^ (n + 1) / ((n + 1).factorial : ℝ) - h x)
        (K * x ^ n / (n.factorial : ℝ) - h' x) x := fun x => (hB x).sub (hd x)
    have hmono : MonotoneOn (fun x : ℝ => K * x ^ (n + 1) / ((n + 1).factorial : ℝ) - h x)
        (Set.Icc (0 : ℝ) r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg x).deriv]
        have := abs_le.mp (hb x ⟨hx.1.le, hx.2.le⟩)
        linarith [this.2]
    have := hmono h0mem hs hs.1
    simp only [] at this
    rw [hB0, h0] at this
    linarith
  -- lower bound: B + h is nondecreasing
  have lo : -(K * s ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤ h s := by
    have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => K * x ^ (n + 1) / ((n + 1).factorial : ℝ) + h x)
        (K * x ^ n / (n.factorial : ℝ) + h' x) x := fun x => (hB x).add (hd x)
    have hmono : MonotoneOn (fun x : ℝ => K * x ^ (n + 1) / ((n + 1).factorial : ℝ) + h x)
        (Set.Icc (0 : ℝ) r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg x).deriv]
        have := abs_le.mp (hb x ⟨hx.1.le, hx.2.le⟩)
        linarith [this.1]
    have := hmono h0mem hs hs.1
    simp only [] at this
    rw [hB0, h0] at this
    linarith
  exact abs_le.mpr ⟨lo, up⟩

theorem abs_lin (p q x y X Y : ℝ) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |p * x + q * y| ≤ |p| * X + |q| * Y := by
  have h1 : |p * x| ≤ |p| * X := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg p)
  have h2 : |q * y| ≤ |q| * Y := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg q)
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩

/-- One component of the induction step. -/
theorem comp_step {X Y Z : ℝ → ℝ} {cX cY cZ : ℕ → ℝ} {p q wX wY wZ sg r : ℝ} {N : ℕ}
    (hsg : 0 ≤ sg)
    (dX : ∀ s, HasDerivAt X (p * Y s + q * Z s) s)
    (hc : ∀ k, cX (k + 1) = p * cY k + q * cZ k) (i0 : cX 0 = X 0)
    (hY : ∀ s ∈ Set.Icc (0 : ℝ) r,
      |Y s - T cY N s| ≤ wY * (sg ^ N * s ^ N / (N.factorial : ℝ)))
    (hZ : ∀ s ∈ Set.Icc (0 : ℝ) r,
      |Z s - T cZ N s| ≤ wZ * (sg ^ N * s ^ N / (N.factorial : ℝ)))
    (hw : |p| * wY + |q| * wZ ≤ wX * sg) :
    ∀ s ∈ Set.Icc (0 : ℝ) r,
      |X s - T cX (N + 1) s| ≤ wX * (sg ^ (N + 1) * s ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  have hshift : ∀ s, T (fun k => cX (k + 1)) N s = p * T cY N s + q * T cZ N s := by
    intro s
    have e : (fun k => cX (k + 1)) = fun k => p * cY k + q * cZ k := funext hc
    rw [e, T_lin]
  have hd : ∀ s, HasDerivAt (fun x => X x - T cX (N + 1) x)
      (p * (Y s - T cY N s) + q * (Z s - T cZ N s)) s := by
    intro s
    have h1 := (dX s).sub (T_hasDeriv cX N s)
    refine h1.congr_deriv ?_
    rw [hshift s]
    ring
  have h0 : (fun x => X x - T cX (N + 1) x) 0 = 0 := by
    show X 0 - T cX (N + 1) 0 = 0
    rw [T_zero_arg, i0]
    ring
  have hb : ∀ s ∈ Set.Icc (0 : ℝ) r,
      |p * (Y s - T cY N s) + q * (Z s - T cZ N s)|
        ≤ (wX * sg ^ (N + 1)) * s ^ N / (N.factorial : ℝ) := by
    intro s hs
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hXN : 0 ≤ sg ^ N * s ^ N / (N.factorial : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg hsg N) (pow_nonneg hs.1 N)) hfac.le
    have h1 := abs_lin p q _ _ _ _ (hY s hs) (hZ s hs)
    have e : |p| * (wY * (sg ^ N * s ^ N / (N.factorial : ℝ)))
        + |q| * (wZ * (sg ^ N * s ^ N / (N.factorial : ℝ)))
        = (|p| * wY + |q| * wZ) * (sg ^ N * s ^ N / (N.factorial : ℝ)) := by ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right hw hXN
    have e2 : wX * sg * (sg ^ N * s ^ N / (N.factorial : ℝ))
        = (wX * sg ^ (N + 1)) * s ^ N / (N.factorial : ℝ) := by ring
    rw [e2] at h2
    exact le_trans h1 h2
  intro s hs
  have h3 := remainder_step h0 hd hb s hs
  have e3 : wX * sg ^ (N + 1) * s ^ (N + 1) / ((N + 1).factorial : ℝ)
      = wX * (sg ^ (N + 1) * s ^ (N + 1) / ((N + 1).factorial : ℝ)) := by ring
  rw [e3] at h3
  exact h3

/-- Main statement, all four components. -/
theorem dot_taylor {A B C D : ℝ → ℝ} {cA cB cC cD : ℕ → ℝ} {al be r : ℝ}
    (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (dA : ∀ s, HasDerivAt A (B s + C s) s)
    (dB : ∀ s, HasDerivAt B (-(al ^ 2) * A s + D s) s)
    (dC : ∀ s, HasDerivAt C (-(be ^ 2) * A s + D s) s)
    (dD : ∀ s, HasDerivAt D (-(al ^ 2) * C s - be ^ 2 * B s) s)
    (bA : ∀ s, |A s| ≤ 1) (bB : ∀ s, |B s| ≤ al) (bC : ∀ s, |C s| ≤ be)
    (bD : ∀ s, |D s| ≤ al * be)
    (iA : cA 0 = A 0) (iB : cB 0 = B 0) (iC : cC 0 = C 0) (iD : cD 0 = D 0)
    (rA : ∀ k, cA (k + 1) = cB k + cC k)
    (rB : ∀ k, cB (k + 1) = -(al ^ 2) * cA k + cD k)
    (rC : ∀ k, cC (k + 1) = -(be ^ 2) * cA k + cD k)
    (rD : ∀ k, cD (k + 1) = -(al ^ 2) * cC k - be ^ 2 * cB k) (N : ℕ) :
    (∀ s ∈ Set.Icc (0 : ℝ) r,
        |A s - T cA N s| ≤ 1 * ((al + be) ^ N * s ^ N / (N.factorial : ℝ))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) r,
        |B s - T cB N s| ≤ al * ((al + be) ^ N * s ^ N / (N.factorial : ℝ))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) r,
        |C s - T cC N s| ≤ be * ((al + be) ^ N * s ^ N / (N.factorial : ℝ))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) r,
        |D s - T cD N s| ≤ al * be * ((al + be) ^ N * s ^ N / (N.factorial : ℝ))) := by
  induction N with
  | zero =>
    refine ⟨fun s _ => ?_, fun s _ => ?_, fun s _ => ?_, fun s _ => ?_⟩
    · simpa [T] using bA s
    · simpa [T] using bB s
    · simpa [T] using bC s
    · simpa [T] using bD s
  | succ n ih =>
    obtain ⟨hA, hB, hC, hD⟩ := ih
    have hsg : 0 ≤ al + be := add_nonneg hal hbe
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact comp_step (p := 1) (q := 1) hsg (fun s => (dA s).congr_deriv (by ring))
        (fun k => by rw [rA k]; ring) iA hB hC (by rw [abs_one]; linarith)
    · exact comp_step (p := -(al ^ 2)) (q := 1) hsg (fun s => (dB s).congr_deriv (by ring))
        (fun k => by rw [rB k]; ring) iB hA hD
        (by rw [abs_neg, abs_of_nonneg (sq_nonneg al), abs_one]; exact le_of_eq (by ring))
    · exact comp_step (p := -(be ^ 2)) (q := 1) hsg (fun s => (dC s).congr_deriv (by ring))
        (fun k => by rw [rC k]; ring) iC hA hD
        (by rw [abs_neg, abs_of_nonneg (sq_nonneg be), abs_one]; exact le_of_eq (by ring))
    · exact comp_step (p := -(al ^ 2)) (q := -(be ^ 2)) hsg
        (fun s => (dD s).congr_deriv (by ring))
        (fun k => by rw [rD k]; ring) iD hC hB
        (by rw [abs_neg, abs_of_nonneg (sq_nonneg al), abs_neg, abs_of_nonneg (sq_nonneg be)]
            exact le_of_eq (by ring))

/-- The dot product itself: `|A(s) - Σ_{k<N} A_k s^k/k!| ≤ ((α+β) s)^N / N!` on `[0, r]`. -/
theorem dot_taylor_A {A B C D : ℝ → ℝ} {cA cB cC cD : ℕ → ℝ} {al be r : ℝ}
    (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (dA : ∀ s, HasDerivAt A (B s + C s) s)
    (dB : ∀ s, HasDerivAt B (-(al ^ 2) * A s + D s) s)
    (dC : ∀ s, HasDerivAt C (-(be ^ 2) * A s + D s) s)
    (dD : ∀ s, HasDerivAt D (-(al ^ 2) * C s - be ^ 2 * B s) s)
    (bA : ∀ s, |A s| ≤ 1) (bB : ∀ s, |B s| ≤ al) (bC : ∀ s, |C s| ≤ be)
    (bD : ∀ s, |D s| ≤ al * be)
    (iA : cA 0 = A 0) (iB : cB 0 = B 0) (iC : cC 0 = C 0) (iD : cD 0 = D 0)
    (rA : ∀ k, cA (k + 1) = cB k + cC k)
    (rB : ∀ k, cB (k + 1) = -(al ^ 2) * cA k + cD k)
    (rC : ∀ k, cC (k + 1) = -(be ^ 2) * cA k + cD k)
    (rD : ∀ k, cD (k + 1) = -(al ^ 2) * cC k - be ^ 2 * cB k) (N : ℕ) :
    ∀ s ∈ Set.Icc (0 : ℝ) r, |A s - T cA N s| ≤ ((al + be) * s) ^ N / (N.factorial : ℝ) := by
  intro s hs
  have h := (dot_taylor hal hbe dA dB dC dD bA bB bC bD iA iB iC iD rA rB rC rD N).1 s hs
  rwa [one_mul, ← mul_pow] at h

end PairDot

#print axioms PairDot.remainder_step
#print axioms PairDot.dot_taylor
#print axioms PairDot.dot_taylor_A
