import CapCeil.CapHighDefs

/-! # High-dot cap window, part 5: semantics (Claude, 2026-12-12)

From the kernel checks (taken here as hypotheses) to: for eleven unit vectors,
`Σ_{a≠b} q(x_a·x_b) ≥ (990 (C - err) - 297 Σλ) / 27`. -/

namespace Thomson.CapHigh
open Finset Thomson.Sem Thomson.Recip
open Thomson.StarInst (V3 dot3 qreal)

/-! ## Evaluation of the certificate polynomials -/

theorem pev_one_eq (c : List ℚ) : pev c 1 = ((c.sum : ℚ) : ℝ) := by
  induction c with
  | nil => simp [pev]
  | cons a c ih => simp [pev, ih]

theorem evM_uni3 (c : List ℚ) (u v w : ℝ) : evM (uni3 c) u v w = pev c u + pev c v + pev c w := by
  simp only [uni3, evM_append, evM_uni, pick]

theorem evM_flat (n : ℕ) (f : ℕ → MP) (u v w : ℝ) :
    evM ((List.range n).flatMap f) u v w = ∑ k ∈ range n, evM (f k) u v w := by
  unfold evM lsum
  rw [List.map_flatMap, sum_flatMap', lsum_range]

theorem evM_LP (u v w : ℝ) : evM LP u v w =
    ∑ i ∈ range 8, (lamL.getD i 0 : ℝ) * (pev (legC (i + 1)) u + pev (legC (i + 1)) v + pev (legC (i + 1)) w) := by
  rw [LP, evM_lin, List.map_map, lsum_range]
  apply Finset.sum_congr rfl; intro i _
  simp only [Function.comp, evM_uni3]

theorem getD_range_map (f : ℕ → K3) (N p : ℕ) (hp : p < N) : ((List.range N).map f).getD p (0, 0, 0) = f p := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp)]; simp

noncomputable def Kf (k : ℕ) (a b c : ℝ) : ℝ := evM (KM k) a b c

theorem Kf_eq (k : ℕ) (a b c : ℝ) : Kf k a b c =
    (∑ p ∈ range (mfL.getD k []).length, ∑ q ∈ range (mfL.getD k []).length,
      (dotZ ((mfL.getD k []).getD p []) ((mfL.getD k []).getD q []) : ℝ) / ((mfD.getD k 1 : ℕ) : ℝ) ^ 2 *
        a ^ p * b ^ q) * (qreal a b c k).1 := by
  rw [Kf, KM, evM_nrm, evM_mul, evM_gram, (evM_RM a b c k).1]
  congr 1
  apply Finset.sum_congr rfl; intro p hp
  apply Finset.sum_congr rfl; intro q hq
  rw [fa, fb, getD_range_map _ _ _ (Finset.mem_range.mp hp), getD_range_map _ _ _ (Finset.mem_range.mp hq)]
  simp [mv]

noncomputable def Yf (k : ℕ) (a b c : ℝ) : ℝ := evM (YM k) a b c

theorem Yf_eq (k : ℕ) (a b c : ℝ) : Yf k a b c =
    Kf k a b c + 1 / 9 * (Kf k a a 1 + Kf k 1 a a + Kf k a 1 a) + 1 / 90 * Kf k 1 1 1 := by
  rw [Yf, YM, evM_lin]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evM_append]
  rw [evM_mapK sAA1 _ a b c a a 1 (fun k => by simp only [mv, sAA1, pow_add, one_pow, pow_zero] <;> ring),
    evM_mapK s1AA _ a b c 1 a a (fun k => by simp only [mv, s1AA, pow_add, one_pow, pow_zero] <;> ring),
    evM_mapK sA1A _ a b c a 1 a (fun k => by simp only [mv, sA1A, pow_add, one_pow, pow_zero] <;> ring),
    evM_mapK s111 _ a b c 1 1 1 (fun k => by simp only [mv, s111, one_pow, pow_zero] <;> ring)]
  simp only [Kf]; push_cast; ring

theorem FY_eq (k : ℕ) (u v w : ℝ) : evM (FYM k) u v w =
    Yf k u v w + Yf k v u w + Yf k u w v + Yf k w v u + Yf k v w u + Yf k w u v := by
  rw [FYM]
  simp only [evM_append]
  rw [evM_mapK pBAC _ u v w v u w (fun k => by simp only [mv, pBAC] <;> ring),
    evM_mapK pACB _ u v w u w v (fun k => by simp only [mv, pACB] <;> ring),
    evM_mapK pCBA _ u v w w v u (fun k => by simp only [mv, pCBA] <;> ring),
    evM_mapK pCAB _ u v w v w u (fun k => by simp only [mv, pCAB] <;> ring),
    evM_mapK pBCA _ u v w w u v (fun k => by simp only [mv, pBCA] <;> ring)]
  simp only [Yf]

theorem sq_rows {L : List (List ℤ)} (h : sqOK L = true) : ∀ r ∈ L, r.length = L.length := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

theorem evM_gram_nonneg (L : List (List ℤ)) (d : ℕ) (fs : List K3) (hsq : sqOK L = true) (u v w : ℝ) :
    0 ≤ evM (gramM L d fs fs) u v w := by
  rw [evM_gram]
  have hg := gram_nonneg L L.length (sq_rows hsq) (fun i => mv u v w (fs.getD i (0, 0, 0)))
  have e : (∑ i ∈ range L.length, ∑ j ∈ range L.length, (dotZ (L.getD i []) (L.getD j []) : ℝ) / (d : ℝ) ^ 2 *
      mv u v w (fs.getD i (0, 0, 0)) * mv u v w (fs.getD j (0, 0, 0))) =
      1 / (d : ℝ) ^ 2 * ∑ i ∈ range L.length, ∑ j ∈ range L.length, (dotZ (L.getD i []) (L.getD j []) : ℝ) *
        mv u v w (fs.getD i (0, 0, 0)) * mv u v w (fs.getD j (0, 0, 0)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e]; exact mul_nonneg (by positivity) hg

theorem SOSM_nonneg (hsq : ∀ s < 5, sqOK (sosL.getD s []) = true) (u v w : ℝ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hdet : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    0 ≤ evM SOSM u v w := by
  rw [SOSM, evM_flat]
  apply Finset.sum_nonneg; intro s hs
  rw [evM_mul]
  have hs5 := Finset.mem_range.mp hs
  apply mul_nonneg _ (evM_gram_nonneg _ _ _ (hsq s hs5) u v w)
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu, sq_abs u]
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [abs_le.mp hv, sq_abs v]
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw, sq_abs w]
  interval_cases s <;> simp [locM, evM, lsum, mv, oneM] <;> nlinarith

/-- The three-point inequality at one triple of dots. -/
theorem pointwise (hchk : l1M (nrmM LHS) ≤ errQ) (hsq : ∀ s < 5, sqOK (sosL.getD s []) = true)
    (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hdet : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    ((CQ - errQ : ℚ) : ℝ) + evM LP u v w + ∑ k ∈ range 5, evM (FYM k) u v w ≤ pev qL u + pev qL v + pev qL w := by
  have h1 := abs_evM_le (nrmM LHS) u v w hu hv hw
  rw [evM_nrm] at h1
  have hS := SOSM_nonneg hsq u v w hu hv hw hdet
  have e : evM LHS u v w = (pev qL u + pev qL v + pev qL w) - evM LP u v w - CQ -
      ∑ k ∈ range 5, evM (FYM k) u v w - evM SOSM u v w := by
    rw [LHS, evM_lin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evM_one, evM_flat, QP, evM_uni3]
    push_cast; ring
  have hc : ((l1M (nrmM LHS) : ℚ) : ℝ) ≤ (errQ : ℝ) := by exact_mod_cast hchk
  rw [e] at h1
  have := (abs_le.mp h1).1
  push_cast
  linarith

end Thomson.CapHigh
