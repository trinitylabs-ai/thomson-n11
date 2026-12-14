import Deg78.Core7

/-! # High-dot cap window, part 1: polynomial algebra and positivity (Claude, 2026-12-12)

Monomial polynomials in three variables with exact rational coefficients (`MP`, evaluation `evM`), the
Fourier kernels `R_k(a,b,c)` (`Re z^k` with `Re z = c - ab`, `|z|² = (1-a²)(1-b²)`), Gram polynomials from
integer factors, and the positivity facts of the three-point bound:
* `fourier_pos`: `Σ_x Σ_y φ_x φ_y R_k(P·x, P·y, x·y) ≥ 0` for a unit pole `P` and unit sites;
* `gram_nonneg`: `Σ_ij (LLᵀ)_ij m_i m_j ≥ 0`. -/

namespace Thomson.CapHigh
open Finset ComplexConjugate
open Thomson.Sem
open Thomson.StarInst (V3 dot3 qreal)

/-! ## Monomial polynomials -/

abbrev MP := List (K3 × ℚ)

noncomputable def mv (u v w : ℝ) (k : K3) : ℝ := u ^ k.1 * v ^ k.2.1 * w ^ k.2.2
noncomputable def evM (c : MP) (u v w : ℝ) : ℝ := lsum (mv u v w) c

def kadd (k l : K3) : K3 := (k.1 + l.1, k.2.1 + l.2.1, k.2.2 + l.2.2)

theorem mv_kadd (u v w : ℝ) (k l : K3) : mv u v w (kadd k l) = mv u v w k * mv u v w l := by
  simp only [mv, kadd, pow_add]; ring

theorem evM_cons (e : K3 × ℚ) (c : MP) (u v w : ℝ) : evM (e :: c) u v w = e.2 * mv u v w e.1 + evM c u v w :=
  lsum_cons _ _ _

theorem evM_nil (u v w : ℝ) : evM [] u v w = 0 := rfl

def mulM (a b : MP) : MP := a.flatMap (fun e => b.map (fun f => (kadd e.1 f.1, e.2 * f.2)))

theorem evM_mul (a b : MP) (u v w : ℝ) : evM (mulM a b) u v w = evM a u v w * evM b u v w := by
  unfold evM lsum mulM
  rw [List.map_flatMap, sum_flatMap', ← sum_map_mul_r]
  apply sum_map_congr; intro e _
  rw [List.map_map, ← sum_map_mul_l]
  apply sum_map_congr; intro f _
  simp only [Function.comp, mv_kadd]; push_cast; ring

def scM (s : ℚ) (c : MP) : MP := c.map (fun e => (e.1, s * e.2))

theorem evM_sc (s : ℚ) (c : MP) (u v w : ℝ) : evM (scM s c) u v w = s * evM c u v w := by
  unfold evM lsum scM
  rw [List.map_map, ← sum_map_mul_l]
  apply sum_map_congr; intro e _
  simp only [Function.comp]; push_cast; ring

theorem evM_append (a b : MP) (u v w : ℝ) : evM (a ++ b) u v w = evM a u v w + evM b u v w :=
  lsum_append _ a b

/-- Linear merge of two key-sorted lists (fuel bounds the recursion; any fuel keeps the value). -/
def mergeF : ℕ → MP → MP → MP
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a :: as, [] => a :: as
  | n + 1, (k, x) :: a, (l, y) :: b =>
      if k = l then (k, x + y) :: mergeF n a b
      else if lt3 k l = true then (k, x) :: mergeF n a ((l, y) :: b)
      else (l, y) :: mergeF n ((k, x) :: a) b

theorem lsum_mergeF (f : K3 → ℝ) : ∀ (n : ℕ) (a b : MP), lsum f (mergeF n a b) = lsum f a + lsum f b
  | 0, a, b => by simp [mergeF, lsum_append]
  | _ + 1, [], b => by simp [mergeF, lsum_nil]
  | _ + 1, a :: as, [] => by simp [mergeF, lsum_nil]
  | n + 1, (k, x) :: a, (l, y) :: b => by
    simp only [mergeF]
    split_ifs with h1 h2
    · subst h1; simp only [lsum_cons, lsum_mergeF f n a b]; push_cast; ring
    · simp only [lsum_cons, lsum_mergeF f n a ((l, y) :: b)]; ring
    · simp only [lsum_cons, lsum_mergeF f n ((k, x) :: a) b]; ring

/-- Merge sort: insertion on short lists, linear merges above. -/
def normF : ℕ → MP → MP
  | 0, r => mergeG lt3 r []
  | d + 1, r => if r.length ≤ 8 then mergeG lt3 r [] else
      mergeF r.length (normF d (r.take (r.length / 2))) (normF d (r.drop (r.length / 2)))

theorem lsum_normF (f : K3 → ℝ) : ∀ (d : ℕ) (r : MP), lsum f (normF d r) = lsum f r
  | 0, r => by simp only [normF]; rw [lsum_mergeG, lsum_nil, add_zero]
  | d + 1, r => by
    simp only [normF]
    split_ifs
    · rw [lsum_mergeG, lsum_nil, add_zero]
    · rw [lsum_mergeF, lsum_normF f d, lsum_normF f d, ← lsum_append, List.take_append_drop]

def nrmM (c : MP) : MP := nzG (normF 24 c)

theorem evM_nrm (c : MP) (u v w : ℝ) : evM (nrmM c) u v w = evM c u v w := by
  unfold evM nrmM; rw [lsum_nzG, lsum_normF]

def oneM : MP := [((0, 0, 0), 1)]
def monoM (k : K3) : MP := [(k, 1)]

theorem evM_one (u v w : ℝ) : evM oneM u v w = 1 := by simp [evM, lsum, oneM, mv]
theorem evM_mono (k : K3) (u v w : ℝ) : evM (monoM k) u v w = mv u v w k := by simp [evM, lsum, monoM]

def linM (ts : List (ℚ × MP)) : MP := ts.flatMap (fun t => scM t.1 t.2)

theorem evM_lin (ts : List (ℚ × MP)) (u v w : ℝ) :
    evM (linM ts) u v w = (ts.map (fun t => (t.1 : ℝ) * evM t.2 u v w)).sum := by
  induction ts with
  | nil => simp [linM, evM, lsum]
  | cons t ts ih =>
    simp only [linM, List.flatMap_cons] at ih ⊢
    rw [evM_append, evM_sc, ih, List.map_cons, List.sum_cons]

/-- Sum of absolute coefficients. -/
def l1M (c : MP) : ℚ := (c.map (fun e => |e.2|)).sum

theorem abs_mv_le (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (k : K3) : |mv u v w k| ≤ 1 := by
  simp only [mv, abs_mul, abs_pow]
  have h1 := pow_le_one₀ (abs_nonneg u) hu (n := k.1)
  have h2 := pow_le_one₀ (abs_nonneg v) hv (n := k.2.1)
  have h3 := pow_le_one₀ (abs_nonneg w) hw (n := k.2.2)
  have := mul_le_one₀ (mul_le_one₀ h1 (by positivity) h2) (by positivity) h3
  simpa using this

theorem abs_evM_le (c : MP) (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |evM c u v w| ≤ l1M c := by
  induction c with
  | nil => simp [evM, lsum, l1M]
  | cons e c ih =>
    rw [evM_cons, show l1M (e :: c) = |e.2| + l1M c by simp [l1M]]
    push_cast
    have h := abs_mv_le u v w hu hv hw e.1
    have h1 : |(e.2 : ℝ) * mv u v w e.1| ≤ |(e.2 : ℝ)| := by
      rw [abs_mul]; nlinarith [abs_nonneg (e.2 : ℝ), abs_nonneg (mv u v w e.1)]
    calc |(e.2 : ℝ) * mv u v w e.1 + evM c u v w| ≤ |(e.2 : ℝ) * mv u v w e.1| + |evM c u v w| :=
          abs_add_le _ _
      _ ≤ |(e.2 : ℝ)| + (l1M c : ℝ) := add_le_add h1 ih

/-! ## One variable inside three -/

def ek : ℕ → K3
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (0, 0, 1)

noncomputable def pick (u v w : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | _ => w

theorem mv_ek (u v w : ℝ) : ∀ s, mv u v w (ek s) = pick u v w s
  | 0 => by simp [mv, ek, pick]
  | 1 => by simp [mv, ek, pick]
  | _ + 2 => by simp [mv, ek, pick]

def uniM : List ℚ → ℕ → MP
  | [], _ => []
  | a :: c, s => ((0, 0, 0), a) :: mulM (monoM (ek s)) (uniM c s)

theorem evM_uni (u v w : ℝ) (s : ℕ) : ∀ c : List ℚ, evM (uniM c s) u v w = Thomson.Recip.pev c (pick u v w s)
  | [] => by simp [uniM, evM, lsum, Thomson.Recip.pev]
  | a :: c => by
    rw [uniM, evM_cons, evM_mul, evM_mono, mv_ek, evM_uni u v w s c]
    simp [Thomson.Recip.pev, mv]

/-! ## Key maps (substitution of variables) -/

def mapK (f : K3 → K3) (c : MP) : MP := c.map (fun e => (f e.1, e.2))

theorem evM_mapK (f : K3 → K3) (c : MP) (u v w u' v' w' : ℝ)
    (hf : ∀ k, mv u v w (f k) = mv u' v' w' k) : evM (mapK f c) u v w = evM c u' v' w' := by
  unfold evM lsum mapK; rw [List.map_map]; apply sum_map_congr; intro e _; simp only [Function.comp, hf]

/-! ## Fourier kernels -/

def r1M : MP := [((0, 0, 1), 1), ((1, 1, 0), -1)]
def nmM : MP := mulM [((0, 0, 0), 1), ((2, 0, 0), -1)] [((0, 0, 0), 1), ((0, 2, 0), -1)]

def RM : ℕ → MP × MP
  | 0 => (oneM, r1M)
  | n + 1 => ((RM n).2, nrmM (linM [(2, mulM r1M (RM n).2), (-1, mulM nmM (RM n).1)]))

theorem evM_r1 (a b c : ℝ) : evM r1M a b c = c - a * b := by simp [evM, lsum, r1M, mv]; ring
theorem evM_nm (a b c : ℝ) : evM nmM a b c = (1 - a ^ 2) * (1 - b ^ 2) := by
  rw [nmM, evM_mul]; simp [evM, lsum, mv]; ring

theorem evM_RM (a b c : ℝ) : ∀ n, evM (RM n).1 a b c = (qreal a b c n).1 ∧ evM (RM n).2 a b c = (qreal a b c n).2
  | 0 => by simp [RM, qreal, evM_one, evM_r1]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := evM_RM a b c n
    refine ⟨by simp only [RM, qreal]; exact h2, ?_⟩
    simp only [RM, qreal]
    rw [evM_nrm, evM_lin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evM_mul, evM_r1, evM_nm, h1, h2]
    push_cast; ring

/-! ## Gram polynomials from integer factors -/

def dotZ : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dotZ l m
  | _, _ => 0

theorem dotZ_eq : ∀ (l m : List ℤ) (R : ℕ), l.length = R → m.length = R →
    (dotZ l m : ℝ) = ∑ r ∈ range R, ((l.getD r 0 : ℤ) : ℝ) * ((m.getD r 0 : ℤ) : ℝ)
  | [], m, R, h1, _ => by
    simp only [List.length_nil] at h1; subst h1; simp [dotZ]
  | a :: l, [], R, h1, h2 => by
    simp only [List.length_cons, List.length_nil] at h1 h2; omega
  | a :: l, b :: m, R, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨l.length, by omega⟩
    rw [Finset.sum_range_succ', dotZ]; push_cast
    rw [dotZ_eq l m R' (by omega) (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem lsum_range (f : ℕ → ℝ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, Finset.sum_range_succ]; simp

/-- `Σ_ij (LLᵀ)_ij / d² · x^(f_i + g_j)` with rows `L_i`. -/
def gramM (L : List (List ℤ)) (d : ℕ) (fs gs : List K3) : MP :=
  (List.range L.length).flatMap (fun i => (List.range L.length).map (fun j =>
    (kadd (fs.getD i (0, 0, 0)) (gs.getD j (0, 0, 0)), (dotZ (L.getD i []) (L.getD j []) : ℚ) / (d : ℚ) ^ 2)))

theorem evM_gram (L : List (List ℤ)) (d : ℕ) (fs gs : List K3) (u v w : ℝ) :
    evM (gramM L d fs gs) u v w = ∑ i ∈ range L.length, ∑ j ∈ range L.length,
      (dotZ (L.getD i []) (L.getD j []) : ℝ) / (d : ℝ) ^ 2 *
        mv u v w (fs.getD i (0, 0, 0)) * mv u v w (gs.getD j (0, 0, 0)) := by
  unfold evM lsum gramM
  rw [List.map_flatMap, sum_flatMap', lsum_range]
  apply Finset.sum_congr rfl; intro i _
  rw [List.map_map, lsum_range]
  apply Finset.sum_congr rfl; intro j _
  simp only [Function.comp, mv_kadd]; push_cast; ring

/-- Rows of length `R`: the Gram form factors through the columns. -/
theorem gram_sum (L : List (List ℤ)) (R : ℕ) (hL : ∀ r ∈ L, r.length = R) (m₁ m₂ : ℕ → ℝ) :
    ∑ i ∈ range L.length, ∑ j ∈ range L.length, (dotZ (L.getD i []) (L.getD j []) : ℝ) * m₁ i * m₂ j =
      ∑ r ∈ range R, (∑ i ∈ range L.length, (((L.getD i []).getD r 0 : ℤ) : ℝ) * m₁ i) *
        (∑ j ∈ range L.length, (((L.getD j []).getD r 0 : ℤ) : ℝ) * m₂ j) := by
  have hrow : ∀ i ∈ range L.length, (L.getD i []).length = R := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
    exact hL _ (List.getElem_mem _)
  calc _ = ∑ i ∈ range L.length, ∑ j ∈ range L.length, ∑ r ∈ range R,
        ((((L.getD i []).getD r 0 : ℤ) : ℝ) * m₁ i) * ((((L.getD j []).getD r 0 : ℤ) : ℝ) * m₂ j) := by
        apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
        rw [dotZ_eq _ _ R (hrow i hi) (hrow j hj), Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _; ring
    _ = ∑ r ∈ range R, ∑ i ∈ range L.length, ∑ j ∈ range L.length,
        ((((L.getD i []).getD r 0 : ℤ) : ℝ) * m₁ i) * ((((L.getD j []).getD r 0 : ℤ) : ℝ) * m₂ j) := by
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
        exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul_sum]

theorem gram_nonneg (L : List (List ℤ)) (R : ℕ) (hL : ∀ r ∈ L, r.length = R) (m : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range L.length, ∑ j ∈ range L.length, (dotZ (L.getD i []) (L.getD j []) : ℝ) * m i * m j := by
  rw [gram_sum L R hL m m]
  exact Finset.sum_nonneg (fun r _ => mul_self_nonneg _)

/-! ## Fourier positivity at a unit pole -/

theorem exists_axis (P : V3) (hP : dot3 P P = 1) : ∃ A : V3, dot3 A A = 1 ∧ 0 < 1 - dot3 P A ^ 2 := by
  have hs : P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 := by
    simp only [dot3, Fin.sum_univ_three] at hP; linarith [hP]
  have d0 : dot3 P ![1, 0, 0] = P 0 := by simp [dot3, Fin.sum_univ_three]
  have d1 : dot3 P ![0, 1, 0] = P 1 := by simp [dot3, Fin.sum_univ_three]
  have d2 : dot3 P ![0, 0, 1] = P 2 := by simp [dot3, Fin.sum_univ_three]
  by_cases h0 : P 0 ^ 2 ≤ 1 / 3
  · exact ⟨![1, 0, 0], by simp [dot3, Fin.sum_univ_three], by rw [d0]; linarith⟩
  by_cases h1 : P 1 ^ 2 ≤ 1 / 3
  · exact ⟨![0, 1, 0], by simp [dot3, Fin.sum_univ_three], by rw [d1]; linarith⟩
  · push_neg at h0 h1
    exact ⟨![0, 0, 1], by simp [dot3, Fin.sum_univ_three], by rw [d2]; linarith⟩

theorem fourier_pos {n : ℕ} (P : V3) (hP : dot3 P P = 1) (x : Fin n → V3) (hx : ∀ i, dot3 (x i) (x i) = 1)
    (φ : Fin n → ℝ) (k : ℕ) :
    0 ≤ ∑ i, ∑ j, φ i * φ j * (qreal (dot3 P (x i)) (dot3 P (x j)) (dot3 (x i) (x j)) k).1 := by
  obtain ⟨A, hA, hρ⟩ := exists_axis P hP
  set ρ := 1 - dot3 P A ^ 2 with hρdef
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  set Z : Fin n → ℂ := fun i => (Thomson.StarInst7.ze P A (x i)) ^ k with hZ
  have key : ∀ i j, (qreal (dot3 P (x i)) (dot3 P (x j)) (dot3 (x i) (x j)) k).1 =
      ((Z i).re * (Z j).re + (Z i).im * (Z j).im) / ρ ^ k := by
    intro i j
    have h := Thomson.StarInst7.gram_q P A (x i) (x j) hP hA (hx i) (hx j) k
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
    rw [eq_div_iff hρk.ne']
    simp only [hZ]; linarith [h]
  have e : ∑ i, ∑ j, φ i * φ j * (qreal (dot3 P (x i)) (dot3 P (x j)) (dot3 (x i) (x j)) k).1 =
      ((∑ i, φ i * (Z i).re) ^ 2 + (∑ i, φ i * (Z i).im) ^ 2) / ρ ^ k := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [key]; ring
  rw [e]; positivity

end Thomson.CapHigh
