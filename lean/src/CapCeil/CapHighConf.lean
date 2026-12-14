import CapCeil.CapHighSem

/-! # High-dot cap window, part 6: eleven unit vectors (Claude, 2026-12-12)

`27 · Σ_{a≠b} q(x_a·x_b) ≥ 990 (C - err) - 297 Σλ` from the pointwise inequality summed over ordered
distinct triples, the pole Fourier positivity of the `K_k` sums, and Legendre pair positivity. -/

namespace Thomson.CapHigh
open Finset Thomson.Sem Thomson.Recip
open Thomson.StarInst (V3 dot3 qreal)

theorem abs_dot_le (y z : V3) (hy : dot3 y y = 1) (hz : dot3 z z = 1) : |dot3 y z| ≤ 1 := by
  simp only [dot3, Fin.sum_univ_three] at *
  rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1), sq_nonneg (y 2 - z 2),
      sq_nonneg (y 0 + z 0), sq_nonneg (y 1 + z 1), sq_nonneg (y 2 + z 2)]

theorem gram_det_nonneg (x y z : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) (hz : dot3 z z = 1) :
    0 ≤ 1 + 2 * dot3 x y * dot3 x z * dot3 y z - dot3 x y ^ 2 - dot3 x z ^ 2 - dot3 y z ^ 2 := by
  have key : dot3 x x * dot3 y y * dot3 z z + 2 * dot3 x y * dot3 x z * dot3 y z - dot3 x x * dot3 y z ^ 2 -
      dot3 y y * dot3 x z ^ 2 - dot3 z z * dot3 x y ^ 2 =
      (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)) ^ 2 := by
    simp only [dot3, Fin.sum_univ_three]; ring
  rw [hx, hy, hz] at key
  nlinarith [key, sq_nonneg (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0))]

section config
variable (x : Fin 11 → V3) (hx : ∀ i, dot3 (x i) (x i) = 1)

noncomputable def TT (a b : Fin 11) : ℝ := dot3 (x a) (x b)

theorem TT_symm (a b : Fin 11) : TT x a b = TT x b a := Thomson.StarInst7.dot3_comm _ _

include hx in
theorem TT_diag (a : Fin 11) : TT x a a = 1 := hx a

theorem D_mono (Y Z : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ t : T3, dst t → Y (TT x t.2.1 t.1) (TT x t.2.2 t.1) (TT x t.2.1 t.2.2) ≤
      Z (TT x t.2.1 t.1) (TT x t.2.2 t.1) (TT x t.2.1 t.2.2)) : D (TT x) Y ≤ D (TT x) Z := by
  unfold D; apply Finset.sum_le_sum; intro t _
  split_ifs with ht
  · exact h t ht
  · exact le_refl _

theorem D_finsum (s : Finset ℕ) (Y : ℕ → ℝ → ℝ → ℝ → ℝ) :
    D (TT x) (fun a b c => ∑ k ∈ s, Y k a b c) = ∑ k ∈ s, D (TT x) (Y k) := by
  unfold D; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
  split_ifs <;> simp

include hx in
/-- Pole Fourier positivity of the `K_k` sums. -/
theorem K_pole_nonneg (hsq : ∀ k < 5, sqOK (mfL.getD k []) = true) (k : ℕ) (hk : k < 5) (e : Fin 11) :
    0 ≤ ∑ i : Fin 11, ∑ j : Fin 11, Kf k (TT x i e) (TT x j e) (TT x i j) := by
  set L := mfL.getD k [] with hL
  set N := L.length
  set dd : ℝ := ((mfD.getD k 1 : ℕ) : ℝ) ^ 2
  have hrows := sq_rows (hsq k hk)
  set φ : ℕ → Fin 11 → ℝ := fun r i => ∑ p ∈ range N, (((L.getD p []).getD r 0 : ℤ) : ℝ) * TT x i e ^ p
  have e1 : ∀ i j : Fin 11, Kf k (TT x i e) (TT x j e) (TT x i j) =
      1 / dd * ∑ r ∈ range N, φ r i * φ r j * (qreal (TT x i e) (TT x j e) (TT x i j) k).1 := by
    intro i j
    rw [Kf_eq]
    have g := gram_sum L N hrows (fun p => TT x i e ^ p) (fun q => TT x j e ^ q)
    have e2 : (∑ p ∈ range N, ∑ q ∈ range N, (dotZ (L.getD p []) (L.getD q []) : ℝ) / dd * TT x i e ^ p * TT x j e ^ q) =
        1 / dd * ∑ p ∈ range N, ∑ q ∈ range N, (dotZ (L.getD p []) (L.getD q []) : ℝ) * TT x i e ^ p * TT x j e ^ q := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    rw [e2, g, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    simp only [φ]; ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e1 i j))]
  simp_rw [← Finset.mul_sum]
  apply mul_nonneg (by positivity)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg; intro r _
  have hf := fourier_pos (x e) (hx e) x hx (φ r) k
  have e3 : ∀ i j : Fin 11, φ r i * φ r j * (qreal (TT x i e) (TT x j e) (TT x i j) k).1 =
      φ r i * φ r j * (qreal (dot3 (x e) (x i)) (dot3 (x e) (x j)) (dot3 (x i) (x j)) k).1 := by
    intro i j
    rw [TT, TT, TT, Thomson.StarInst7.dot3_comm (x i) (x e), Thomson.StarInst7.dot3_comm (x j) (x e)]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e3 i j))]
  exact hf

include hx in
/-- Legendre pair positivity from the addition identities. -/
theorem leg_all_nonneg (hadd : ∀ l < 9, nrmM (addM l) = []) (hw : ∀ l < 9, ∀ m < l + 1, 0 ≤ wA l m)
    (l : ℕ) (hl : l < 9) : 0 ≤ ∑ i : Fin 11, ∑ j : Fin 11, pev (legC l) (TT x i j) := by
  set E : V3 := ![0, 0, 1]
  have hE : dot3 E E = 1 := by simp [E, dot3, Fin.sum_univ_three]
  have hid : ∀ a b c : ℝ, pev (legC l) c =
      ∑ m ∈ range (l + 1), (wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1) := by
    intro a b c
    have h0 : evM (addM l) a b c = 0 := by rw [← evM_nrm, hadd l hl]; rfl
    rw [addM, evM_lin, List.map_append, List.sum_append, List.map_map, lsum_range] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp, evM_uni, pick,
      evM_mul, (evM_RM _ _ _ _).1] at h0
    push_cast at h0
    linarith [h0, show (∑ m ∈ range (l + 1), -(wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1)) =
      -∑ m ∈ range (l + 1), (wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1) by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro m _; ring]
  have e : ∑ i : Fin 11, ∑ j : Fin 11, pev (legC l) (TT x i j) =
      ∑ m ∈ range (l + 1), (wA l m : ℝ) * ∑ i : Fin 11, ∑ j : Fin 11,
        pev (gD l m) (dot3 E (x i)) * pev (gD l m) (dot3 E (x j)) *
          (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1 := by
    calc _ = ∑ i : Fin 11, ∑ j : Fin 11, ∑ m ∈ range (l + 1), (wA l m : ℝ) *
          (pev (gD l m) (dot3 E (x i)) * pev (gD l m) (dot3 E (x j)) *
            (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [TT, hid (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j))]
      _ = ∑ m ∈ range (l + 1), ∑ i : Fin 11, ∑ j : Fin 11, (wA l m : ℝ) *
          (pev (gD l m) (dot3 E (x i)) * pev (gD l m) (dot3 E (x j)) *
            (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1) := by
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]; exact Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [e]
  apply Finset.sum_nonneg; intro m hm
  exact mul_nonneg (by exact_mod_cast hw l hl m (Finset.mem_range.mp hm))
    (fourier_pos E hE x hx (fun i => pev (gD l m) (dot3 E (x i))) m)

theorem sum_pairs_split (f : Fin 11 → Fin 11 → ℝ) :
    ∑ p : Fin 11 × Fin 11, f p.1 p.2 = (∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then f p.1 p.2 else 0) + ∑ e : Fin 11, f e e := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  have : ∀ i, f e i = (if e ≠ i then f e i else 0) + (if e = i then f e i else 0) := by
    intro i; by_cases h : e = i <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]; simp

include hx in
theorem PS_leg (hadd : ∀ l < 9, nrmM (addM l) = []) (hw : ∀ l < 9, ∀ m < l + 1, 0 ≤ wA l m)
    (hone : ∀ l < 9, (legC l).sum = 1) (l : ℕ) (hl : l < 9) : -11 ≤ PS (TT x) (pev (legC l)) := by
  have h := leg_all_nonneg x hx hadd hw l hl
  have hs := sum_pairs_split (fun a b => pev (legC l) (TT x a b))
  beta_reduce at hs
  have hdiag : ∑ e : Fin 11, pev (legC l) (TT x e e) = 11 := by
    simp only [TT_diag x hx, pev_one_eq, hone l hl, Rat.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hall := Fintype.sum_prod_type' (fun a b => pev (legC l) (TT x a b))
  beta_reduce at hall
  unfold PS
  linarith

include hx in
/-- The pair sum bound. -/
theorem pair_bound (hchk : l1M (nrmM LHS) ≤ errQ) (hsos : ∀ s < 5, sqOK (sosL.getD s []) = true)
    (hmf : ∀ k < 5, sqOK (mfL.getD k []) = true) (hadd : ∀ l < 9, nrmM (addM l) = [])
    (hw : ∀ l < 9, ∀ m < l + 1, 0 ≤ wA l m) (hone : ∀ l < 9, (legC l).sum = 1)
    (hlam : ∀ i < 8, 0 ≤ lamL.getD i 0) :
    990 * ((CQ - errQ : ℚ) : ℝ) - 297 * ∑ i ∈ range 8, (lamL.getD i 0 : ℝ) ≤ 27 * PS (TT x) (pev qL) := by
  have hT := TT_symm x
  have h1 := TT_diag x hx
  -- D of both sides of the pointwise inequality
  have hmono := D_mono x
    (fun a b c => ((CQ - errQ : ℚ) : ℝ) + evM LP a b c + ∑ k ∈ range 5, evM (FYM k) a b c)
    (fun a b c => pev qL a + pev qL b + pev qL c)
    (fun t _ => pointwise hchk hsos _ _ _ (abs_dot_le _ _ (hx _) (hx _)) (abs_dot_le _ _ (hx _) (hx _))
      (abs_dot_le _ _ (hx _) (hx _)) (by
        have g := gram_det_nonneg (x t.1) (x t.2.1) (x t.2.2) (hx _) (hx _) (hx _)
        simp only [TT]
        rw [Thomson.StarInst7.dot3_comm (x t.2.1) (x t.1), Thomson.StarInst7.dot3_comm (x t.2.2) (x t.1)]
        nlinarith [g]))
  -- left side
  have hL : D (TT x) (fun a b c => pev qL a + pev qL b + pev qL c) = 27 * PS (TT x) (pev qL) := by
    rw [D_add, D_add, D_first _ hT, D_second _ hT, D_third]; ring
  -- right side
  have hR1 : D (TT x) (fun a b c => ((CQ - errQ : ℚ) : ℝ) + evM LP a b c + ∑ k ∈ range 5, evM (FYM k) a b c) =
      990 * ((CQ - errQ : ℚ) : ℝ) + D (TT x) (fun a b c => evM LP a b c) +
        ∑ k ∈ range 5, D (TT x) (fun a b c => evM (FYM k) a b c) := by
    rw [D_add, D_add, D_const, D_finsum]
  have hLP : D (TT x) (fun a b c => evM LP a b c) =
      ∑ i ∈ range 8, (lamL.getD i 0 : ℝ) * (27 * PS (TT x) (pev (legC (i + 1)))) := by
    simp_rw [evM_LP]
    rw [D_finsum]; apply Finset.sum_congr rfl; intro i _
    rw [D_smul, D_add, D_add, D_first _ hT, D_second _ hT, D_third]
    ring
  have hFY : ∀ k ∈ range 5, 0 ≤ D (TT x) (fun a b c => evM (FYM k) a b c) := by
    intro k hk
    have hk5 := Finset.mem_range.mp hk
    simp_rw [FY_eq]
    have hY0 : D (TT x) (Yf k) = D (TT x) (Kf k) + 1 / 9 * D (TT x) (fun a _ _ => Kf k a a 1 + Kf k 1 a a + Kf k a 1 a) +
        1 / 90 * D (TT x) (fun _ _ _ => Kf k 1 1 1) := by
      unfold D
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _
      split_ifs
      · rw [Yf_eq]
      · simp
    have hY : D (TT x) (Yf k) = ∑ t : T3, Kf k (TT x t.2.1 t.1) (TT x t.2.2 t.1) (TT x t.2.1 t.2.2) := by
      rw [hY0, full_split (TT x) hT h1 (Kf k), D_first _ hT, D_const]
      ring
    have hK : 0 ≤ ∑ t : T3, Kf k (TT x t.2.1 t.1) (TT x t.2.2 t.1) (TT x t.2.1 t.2.2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_nonneg; intro e _
      rw [Fintype.sum_prod_type]
      exact K_pole_nonneg x hx hmf k hk5 e
    have h6 : D (TT x) (fun a b c => Yf k a b c + Yf k b a c + Yf k a c b + Yf k c b a + Yf k b c a + Yf k c a b) =
        6 * D (TT x) (Yf k) := by
      rw [D_add, D_add, D_add, D_add, D_add]
      rw [D_bac _ hT (Yf k), D_acb _ hT (Yf k), D_cba _ hT (Yf k), D_bca _ hT (Yf k), D_cab _ hT (Yf k)]
      ring
    rw [h6]; linarith
  have hPS : ∀ i ∈ range 8, (lamL.getD i 0 : ℝ) * (27 * PS (TT x) (pev (legC (i + 1)))) ≥
      (lamL.getD i 0 : ℝ) * (27 * (-11)) := by
    intro i hi
    have hi8 := Finset.mem_range.mp hi
    have := PS_leg x hx hadd hw hone (i + 1) (by omega)
    have hl : (0 : ℝ) ≤ (lamL.getD i 0 : ℝ) := by exact_mod_cast hlam i hi8
    nlinarith
  rw [hL, hR1, hLP] at hmono
  have hs1 := Finset.sum_le_sum hPS
  have hs2 := Finset.sum_nonneg hFY
  have e4 : ∑ i ∈ range 8, (lamL.getD i 0 : ℝ) * (27 * (-11)) = -297 * ∑ i ∈ range 8, (lamL.getD i 0 : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  linarith

end config

end Thomson.CapHigh
