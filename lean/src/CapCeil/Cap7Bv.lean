import CapCeil.Cap7Psd
import CapCeil.Cap55Bv

/-! # Covering radius 53.25°–55° (w7), part 3: the two-population polar BV blocks (Claude, 2026-12-12)

Coordinates `(B, a)`, `a < n1`, then `(O, a)`, `a < n1`. Entry `(i, j)` is
`Σ_{s,t ∈ {b} ∪ o} α_i(s) α_j(t) R_k(y·s, y·t, s·t)` with `α_{(B,a)} = T_a(x̂_b)` at `b`, `α_{(O,a)} = T_a(x̂_o)/10` at
each `o`; the semantic parts are `T_aT_b(1-h_b²)^k` (BB), `avg_{BO} T_aT_bR_k` (BO) and
`(9/10) avg_{OO} T_aT_bR_k + (1/10) avg_O T_aT_b(1-h²)^k` (OO). Positive semidefinite by `fourier_pos` at the pole. -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem dsum_cons {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ s, ∑ t, F s t = F 0 0 + ∑ m : Fin n, F 0 m.succ + ∑ m : Fin n, F m.succ 0 +
      ∑ m : Fin n, ∑ m' : Fin n, F m.succ m'.succ := by
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]; ring

/-- Gram matrices of pole Fourier sums are positive semidefinite. -/
theorem gram_psd {m : ℕ} (P : V3) (hP : dot3 P P = 1) (x : Fin m → V3) (hx : ∀ i, dot3 (x i) (x i) = 1)
    (k n : ℕ) (α : ℕ → Fin m → ℝ) (v : ℕ → ℝ) :
    0 ≤ ∑ a ∈ range n, ∑ b ∈ range n, v a * (∑ s : Fin m, ∑ t : Fin m, α a s * α b t *
      (qreal (dot3 P (x s)) (dot3 P (x t)) (dot3 (x s) (x t)) k).1) * v b := by
  set R : Fin m → Fin m → ℝ := fun s t => (qreal (dot3 P (x s)) (dot3 P (x t)) (dot3 (x s) (x t)) k).1 with hR
  set ψ : Fin m → ℝ := fun s => ∑ a ∈ range n, v a * α a s with hψ
  have hf : 0 ≤ ∑ s : Fin m, ∑ t : Fin m, ψ s * ψ t * R s t := Thomson.CapHigh.fourier_pos P hP x hx ψ k
  have e : ∑ a ∈ range n, ∑ b ∈ range n, v a * (∑ s : Fin m, ∑ t : Fin m, α a s * α b t * R s t) * v b =
      ∑ s : Fin m, ∑ t : Fin m, ψ s * ψ t * R s t := by
    have s1 : ∀ a b, v a * (∑ s : Fin m, ∑ t : Fin m, α a s * α b t * R s t) * v b =
        ∑ s : Fin m, ∑ t : Fin m, v a * α a s * (v b * α b t) * R s t := by
      intro a b; rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
    simp_rw [s1]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    simp only [hψ]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
  rw [e]; exact hf

noncomputable def pts (c : Cfg7) : Fin 11 → V3 := Fin.cons c.b c.o

noncomputable def alpha (sc : Scheme) (c : Cfg7) (n1 j : ℕ) : Fin 11 → ℝ :=
  Fin.cons (if j < n1 then cheb j (nx sc 0 (dot3 c.y c.b)) else 0)
    (fun m => if j < n1 then 0 else cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m))) / 10)

noncomputable def G7 (sc : Scheme) (c : Cfg7) (k n1 i j : ℕ) : ℝ :=
  ∑ s : Fin 11, ∑ t : Fin 11, alpha sc c n1 i s * alpha sc c n1 j t *
    (qreal (dot3 c.y (pts c s)) (dot3 c.y (pts c t)) (dot3 (pts c s) (pts c t)) k).1

theorem G7_symm (sc : Scheme) (c : Cfg7) (k n1 i j : ℕ) : G7 sc c k n1 i j = G7 sc c k n1 j i := by
  unfold G7
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro z _
  rw [Thomson.StarInst7.qreal_symm, Thomson.StarInst7.dot3_comm (pts c z) (pts c x)]; ring

theorem su_val' (sc : Scheme) (a b g : ℕ) (hr : (sc.cst a).2.1 ≠ 0) (t : ℝ) :
    ev3 (uvt sc a b g).su (nx sc a t) 0 0 = 1 - t ^ 2 := by
  have hu : ev3 (uvt sc a b g).u (nx sc a t) 0 0 = t := ev3_crd3 sc a 0 hr _ _ _ _ (by simp)
  simp only [UVT.su, ev3_linN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN, ev3_one, hu]
  push_cast; ring

theorem bv7_entry (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n1 k wdB wqB wqO wdO : ℕ) (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows (2 * n1) (.gen P) = true)
    (hP : ∀ j < 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = bvParts n1 wdB wqB wqO wdO i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 1 2).su k) (hWqB : W.getD wqB [] = (uvt sc 0 1 2).q k)
    (hWqO : W.getD wqO [] = (uvt sc 1 1 3).q k) (hWdO : W.getD wdO [] = powN (uvt sc 1 1 3).su k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * n1) :
    rval (rowAt rows i j) (fun r => ext (yv sc c) (cols.getD r 0)) = G7 sc c k n1 i j := by
  rw [blockOK_entry (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem7 sc h c hy.good) W cols rows _ _ hok hij hj]
  simp only [BSpec.parts, hP j hj i hij]
  have hS0 : c.samp 0 = c.sB := rfl
  have hS1 : c.samp 1 = c.sO := rfl
  have hS2 : c.samp 2 = c.sBO := rfl
  have hS3 : c.samp 3 = c.sOO := rfl
  have qB : ∀ m : Fin 10, ev3 ((uvt sc 0 1 2).q k) (nx sc 0 (dot3 c.y c.b)) (nx sc 1 (dot3 c.y (c.o m)))
      (nx sc 2 (dot3 c.b (c.o m))) = (qreal (dot3 c.y c.b) (dot3 c.y (c.o m)) (dot3 c.b (c.o m)) k).1 := by
    intro m; obtain ⟨hu, hv, ht⟩ := uvtBO_val sc h c m
    exact (ev3_qpair (uvt sc 0 1 2) _ _ _ _ _ _ hu hv ht k).1
  have qO : ∀ m m' : Fin 10, ev3 ((uvt sc 1 1 3).q k) (nx sc 1 (dot3 c.y (c.o m))) (nx sc 1 (dot3 c.y (c.o m')))
      (nx sc 3 (dot3 (c.o m) (c.o m'))) = (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 := by
    intro m m'; obtain ⟨hu, hv, ht⟩ := uvtOO_val sc h c m m'
    exact (ev3_qpair (uvt sc 1 1 3) _ _ _ _ _ _ hu hv ht k).1
  have dB : ev3 (powN (uvt sc 0 1 2).su k) (nx sc 0 (dot3 c.y c.b)) 0 0 = (1 - dot3 c.y c.b ^ 2) ^ k :=
    Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 0 1 2 (h.pos 0 (by norm_num)).1 _) k
  have dO : ∀ m : Fin 10, ev3 (powN (uvt sc 1 1 3).su k) (nx sc 1 (dot3 c.y (c.o m))) 0 0 =
      (1 - dot3 c.y (c.o m) ^ 2) ^ k :=
    fun m => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 1 1 3 (h.pos 1 (by norm_num)).1 _) k
  have diagB : (qreal (dot3 c.y c.b) (dot3 c.y c.b) (dot3 c.b c.b) k).1 = (1 - dot3 c.y c.b ^ 2) ^ k := by
    rw [hy.unitB]; exact (Thomson.StarInst7.qreal_diag _ k).1
  have diagO : ∀ m : Fin 10, (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m)) (dot3 (c.o m) (c.o m)) k).1 =
      (1 - dot3 c.y (c.o m) ^ 2) ^ k := by
    intro m; rw [hy.unitO m]; exact (Thomson.StarInst7.qreal_diag _ k).1
  unfold G7
  rw [dsum_cons]
  simp only [alpha, pts, Fin.cons_zero, Fin.cons_succ]
  by_cases hjn : j < n1
  · -- both in B
    have hin : i < n1 := lt_of_le_of_lt hij hjn
    simp only [bvParts, if_pos hjn, if_pos hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero]
    simp only [Sx, Ox, Cx, crdG, if_pos (show (0 : ℕ) < 4 by norm_num), if_pos (show (0 : ℕ) < 2 by norm_num), hWdB, hS0,
      Cfg7.avg_sB, m3, cheb_zero, mul_one, one_mul, dB, diagB]
    push_cast; ring
  · by_cases hin : i < n1
    · -- B then O
      simp only [bvParts, if_neg hjn, if_pos hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 4 by norm_num), crdG2, hWqB, hS2, Cfg7.avg_sBO, m3, cheb_zero,
        mul_one, one_mul, qB]
      push_cast
      rw [Finset.sum_div, one_mul]
      apply Finset.sum_congr rfl; intro m _; ring
    · -- both in O
      simp only [bvParts, if_neg hjn, if_neg hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [Sx, Ox, Cx, if_pos (show (3 : ℕ) < 4 by norm_num), if_pos (show (1 : ℕ) < 4 by norm_num), crdG3,
        hWqO, hWdO, hS3, hS1]
      rw [Cfg7.avg_sOO, Cfg7.avg_sO]
      simp only [crdG, if_pos (show (1 : ℕ) < 2 by norm_num), m3, cheb_zero, mul_one, one_mul]
      simp only [qO, dO]
      -- split the double sum into off-diagonal and diagonal parts
      have split : ∀ m : Fin 10, ∑ m' : Fin 10, cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) / 10 *
          (cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) / 10) *
          (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 =
          (∑ m' : Fin 10, if m' ≠ m then (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 *
            cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) else 0) / 100 +
          (1 - dot3 c.y (c.o m) ^ 2) ^ k * cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) *
            cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m))) / 100 := by
        intro m
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        rw [if_neg (not_not.mpr rfl), zero_add, diagO m]
        have : ∀ m' ∈ (univ : Finset (Fin 10)).erase m,
            (if m' ≠ m then (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 *
              cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) else 0) =
            (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 *
              cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) := by
          intro m' hm'; rw [if_pos (Finset.mem_erase.mp hm').1]
        rw [Finset.sum_congr rfl this, Finset.sum_div]
        have e2 : ∀ m' ∈ (univ : Finset (Fin 10)).erase m,
            cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) / 10 * (cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) / 10) *
              (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 =
            (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 *
              cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) / 100 := by
          intro m' _; ring
        rw [Finset.sum_congr rfl e2]; ring
      simp only [split, Finset.sum_add_distrib]
      simp only [← Finset.sum_div]
      push_cast
      ring

theorem bv7_psd (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n1 k wdB wqB wqO wdO : ℕ) (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows (2 * n1) (.gen P) = true)
    (hP : ∀ j < 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = bvParts n1 wdB wqB wqO wdO i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 1 2).su k) (hWqB : W.getD wqB [] = (uvt sc 0 1 2).q k)
    (hWqO : W.getD wqO [] = (uvt sc 1 1 3).q k) (hWdO : W.getD wdO [] = powN (uvt sc 1 1 3).su k) :
    PSDn (matOf rows cols (ext (yv sc c))) (2 * n1) := by
  intro v
  have hM : ∀ a ∈ range (2 * n1), ∀ b ∈ range (2 * n1), matOf rows cols (ext (yv sc c)) a b = G7 sc c k n1 a b := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    unfold matOf
    split_ifs with hab
    · exact bv7_entry sc h c hy W cols rows n1 k wdB wqB wqO wdO P hok hP hWdB hWqB hWqO hWdO hab hb'
    · rw [bv7_entry sc h c hy W cols rows n1 k wdB wqB wqO wdO P hok hP hWdB hWqB hWqO hWdO (by omega) ha', G7_symm]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => by rw [hM a ha b hb]))]
  have hpts : ∀ s, dot3 (pts c s) (pts c s) = 1 := by
    intro s; refine Fin.cases ?_ (fun m => ?_) s
    · simpa [pts] using hy.unitB
    · simpa [pts] using hy.unitO m
  exact gram_psd c.y hy.unitY (pts c) hpts k (2 * n1) (fun a => alpha sc c n1 a) v

end Thomson.Cap7
