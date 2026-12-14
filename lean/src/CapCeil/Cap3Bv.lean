import CapCeil.Cap3Psd
import CapCeil.Cap7Bv
import CapCeil.Cap55Add

/-! # Active-triangle `(3, 8)` + `native3` Fourier / BV / spherical PSD blocks (`Cap3Bv`)

Pure-kernel proofs (`0 sorry`, `0 native_decide`, `0 custom axiom`) of positive semidefiniteness for:
1. `bv3_psd`: `joint_polar_BV:k` (`2 * n1`, pole `c.y`, populations `B (3)` and `O (8)`).
2. `sph3_psd`: `joint_spherical:l` (`3 × 3`, Legendre addition theorem on `{c.y} ∪ B ∪ O`).
3. `pivB_psd`: `joint_physical_pivot:B:k` (`nP + 2 * n1`) AND `native3:polar:B:k` (`nP = 0`),
   averaging pole-Fourier Gram matrices over the 3 active anchors `c.b a0`.
4. `pivO_psd`: `joint_physical_pivot:O:k` (`nP + 2 * n1`) AND `native3:polar:O:k` (`nP = 0`),
   averaging pole-Fourier Gram matrices over the 8 ordinary anchors `c.o m0`. -/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)
open Thomson.Cap55 (Pl Pl_one_fst pev_legC legS ev3_legS)
open Thomson.Cap7 (gram_psd su_val')

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## `(3, 8)` site indexing and diagonal sum splits -/

def pts3 (c : Cfg3) (i : Fin 11) : V3 :=
  if h : i.val < 3 then c.b ⟨i.val, h⟩ else c.o ⟨i.val - 3, by omega⟩

theorem pts3_b (c : Cfg3) (a : Fin 3) : pts3 c (Fin.castAdd 8 a) = c.b a := by
  unfold pts3; simp [a.isLt]

theorem pts3_o (c : Cfg3) (m : Fin 8) : pts3 c (Fin.natAdd 3 m) = c.o m := by
  unfold pts3
  have h : ¬ (3 + m.val < 3) := by omega
  simp [Fin.natAdd, h]

theorem sum11_38 (f : Fin 11 → ℝ) :
    ∑ i : Fin 11, f i = (∑ a : Fin 3, f (Fin.castAdd 8 a)) + (∑ m : Fin 8, f (Fin.natAdd 3 m)) :=
  @Fin.sum_univ_add ℝ _ 3 8 f

theorem unit_pts3 {sc : Scheme} (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (i : Fin 11) :
    dot3 (pts3 c i) (pts3 c i) = 1 := by
  unfold pts3; split_ifs with h
  · exact hy.unitB ⟨i.val, h⟩
  · exact hy.unitO ⟨i.val - 3, by omega⟩

theorem dsum_split {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, F i j =
      (∑ i : Fin N, ∑ j : Fin N, if j ≠ i then F i j else 0) + ∑ i : Fin N, F i i := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, F i j =
      (∑ j : Fin N, if j ≠ i then F i j else 0) + F i i := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        if_neg (not_not.mpr rfl), zero_add]
    have hcon : ∑ x ∈ (univ : Finset (Fin N)).erase i, (if x ≠ i then F i x else 0) =
        ∑ x ∈ (univ : Finset (Fin N)).erase i, F i x :=
      Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_erase.mp hx).1)
    rw [hcon]; ring
  simp_rw [hrow, Finset.sum_add_distrib]

theorem dsum_ne_split {N : ℕ} (i0 : Fin N) (F : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i ≠ i0 ∧ j ≠ i0 then F i j else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ i0 ∧ j ≠ i0 ∧ j ≠ i then F i j else 0) +
      ∑ i : Fin N, (if i ≠ i0 then F i i else 0) := by
  rw [dsum_split (fun i j => if i ≠ i0 ∧ j ≠ i0 then F i j else 0)]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h1 : i ≠ i0 <;> by_cases h2 : j ≠ i0 <;> by_cases h3 : j ≠ i <;> simp [h1, h2, h3]
  · apply Finset.sum_congr rfl; intro i _
    by_cases h1 : i ≠ i0 <;> simp [h1]

/-! ## 1. `joint_polar_BV:k` (`bv3_psd`) -/

def bv3Parts (n1 wdB wqBB wqBO wqOO wdO i j : ℕ) : List Part :=
  if j < n1 then
    [⟨2 / 3, 2, (i, 0, 0), (0, j, 0), wqBB⟩, ⟨1 / 3, 0, (i, 0, 0), (j, 0, 0), wdB⟩]
  else if i < n1 then
    [⟨1, 3, (i, 0, 0), (0, j - n1, 0), wqBO⟩]
  else
    [⟨7 / 8, 4, (i - n1, 0, 0), (0, j - n1, 0), wqOO⟩,
     ⟨1 / 8, 1, (i - n1, 0, 0), (j - n1, 0, 0), wdO⟩]

noncomputable def alpha3 (sc : Scheme) (c : Cfg3) (n1 j : ℕ) (i : Fin 11) : ℝ :=
  if h : i.val < 3 then
    if j < n1 then cheb j (nx sc 0 (dot3 c.y (c.b ⟨i.val, h⟩))) / 3 else 0
  else
    if j < n1 then 0 else cheb (j - n1) (nx sc 1 (dot3 c.y (c.o ⟨i.val - 3, by omega⟩))) / 8

theorem alpha3_b (sc : Scheme) (c : Cfg3) (n1 j : ℕ) (a : Fin 3) :
    alpha3 sc c n1 j (Fin.castAdd 8 a) =
      if j < n1 then cheb j (nx sc 0 (dot3 c.y (c.b a))) / 3 else 0 := by
  unfold alpha3; simp [a.isLt]

theorem alpha3_o (sc : Scheme) (c : Cfg3) (n1 j : ℕ) (m : Fin 8) :
    alpha3 sc c n1 j (Fin.natAdd 3 m) =
      if j < n1 then 0 else cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m))) / 8 := by
  unfold alpha3
  have h : ¬ (3 + m.val < 3) := by omega
  simp [Fin.natAdd, h]

noncomputable def G3bv (sc : Scheme) (c : Cfg3) (k n1 i j : ℕ) : ℝ :=
  ∑ s1 : Fin 11, ∑ s2 : Fin 11, alpha3 sc c n1 i s1 * alpha3 sc c n1 j s2 *
    (qreal (dot3 c.y (pts3 c s1)) (dot3 c.y (pts3 c s2)) (dot3 (pts3 c s1) (pts3 c s2)) k).1

theorem G3bv_symm (sc : Scheme) (c : Cfg3) (k n1 i j : ℕ) :
    G3bv sc c k n1 i j = G3bv sc c k n1 j i := by
  unfold G3bv; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro z _
  rw [Thomson.StarInst7.qreal_symm, Thomson.StarInst7.dot3_comm (pts3 c z) (pts3 c x)]; ring

theorem bv3_entry (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (n1 k wdB wqBB wqBO wqOO wdO : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (2 * n1) (.gen P) = true)
    (hP : ∀ j < 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = bv3Parts n1 wdB wqBB wqBO wqOO wdO i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 0 2).su k)
    (hWqBB : W.getD wqBB [] = (uvt sc 0 0 2).q k)
    (hWqBO : W.getD wqBO [] = (uvt sc 0 1 3).q k)
    (hWqOO : W.getD wqOO [] = (uvt sc 1 1 4).q k)
    (hWdO : W.getD wdO [] = powN (uvt sc 1 1 4).su k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * n1) :
    rval (rowAt rows i j) (fun r => ext (yv3 sc nt c) (cols.getD r 0)) = G3bv sc c k n1 i j := by
  rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
        W cols rows _ _ hok hij hj]
  simp only [BSpec.parts, hP j hj i hij]
  have qBB : ∀ a a' : Fin 3, ev3 ((uvt sc 0 0 2).q k) (nx sc 0 (dot3 c.y (c.b a)))
      (nx sc 0 (dot3 c.y (c.b a'))) (nx sc 2 (dot3 (c.b a) (c.b a'))) =
      (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a')) k).1 := by
    intro a a'
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a'))
    exact (ev3_qpair (uvt sc 0 0 2) _ _ _ _ _ _ hu hv ht k).1
  have qBO : ∀ (a : Fin 3) (m : Fin 8), ev3 ((uvt sc 0 1 3).q k) (nx sc 0 (dot3 c.y (c.b a)))
      (nx sc 1 (dot3 c.y (c.o m))) (nx sc 3 (dot3 (c.b a) (c.o m))) =
      (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m)) k).1 := by
    intro a m
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m))
    exact (ev3_qpair (uvt sc 0 1 3) _ _ _ _ _ _ hu hv ht k).1
  have qOO : ∀ m m' : Fin 8, ev3 ((uvt sc 1 1 4).q k) (nx sc 1 (dot3 c.y (c.o m)))
      (nx sc 1 (dot3 c.y (c.o m'))) (nx sc 4 (dot3 (c.o m) (c.o m'))) =
      (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 := by
    intro m m'
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m'))
    exact (ev3_qpair (uvt sc 1 1 4) _ _ _ _ _ _ hu hv ht k).1
  have dB : ∀ a : Fin 3, ev3 (powN (uvt sc 0 0 2).su k) (nx sc 0 (dot3 c.y (c.b a))) 0 0 =
      (1 - dot3 c.y (c.b a) ^ 2) ^ k :=
    fun a => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 0 0 2 (h.pos 0 (by norm_num)).1 _) k
  have dO : ∀ m : Fin 8, ev3 (powN (uvt sc 1 1 4).su k) (nx sc 1 (dot3 c.y (c.o m))) 0 0 =
      (1 - dot3 c.y (c.o m) ^ 2) ^ k :=
    fun m => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 1 1 4 (h.pos 1 (by norm_num)).1 _) k
  have diagB : ∀ a : Fin 3, (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.b a)) (dot3 (c.b a) (c.b a)) k).1 =
      (1 - dot3 c.y (c.b a) ^ 2) ^ k := fun a => by rw [hy.unitB a]; exact (Thomson.StarInst7.qreal_diag _ k).1
  have diagO : ∀ m : Fin 8, (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m)) (dot3 (c.o m) (c.o m)) k).1 =
      (1 - dot3 c.y (c.o m) ^ 2) ^ k := fun m => by rw [hy.unitO m]; exact (Thomson.StarInst7.qreal_diag _ k).1
  unfold G3bv
  rw [sum11_38, Finset.sum_congr rfl (fun a _ => sum11_38 _), Finset.sum_congr rfl (fun m _ => sum11_38 _)]
  simp only [alpha3_b, alpha3_o, pts3_b, pts3_o]
  by_cases hjn : j < n1
  · have hin : i < n1 := lt_of_le_of_lt hij hjn
    simp only [bv3Parts, if_pos hjn, if_pos hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero]
    simp only [Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
      if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 2 = c.sBB from rfl, show c.samp 0 = c.sB from rfl, hWqBB, hWdB]
    rw [dsum_split, Cfg3.avg_sBB, Cfg3.avg_sB]
    simp only [crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), if_pos (show (0 : ℕ) < 2 by norm_num),
      show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl, m3, cheb_zero, one_mul, mul_one,
      qBB, dB, diagB]
    have e1 : ∑ a : Fin 3, ∑ a' : Fin 3,
        (if a' ≠ a then cheb i (nx sc 0 (dot3 c.y (c.b a))) / 3 *
          (cheb j (nx sc 0 (dot3 c.y (c.b a'))) / 3) *
          (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a')) k).1 else 0) =
        (∑ a : Fin 3, ∑ a' : Fin 3,
          if a' ≠ a then (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a')) k).1 *
            cheb i (nx sc 0 (dot3 c.y (c.b a))) * cheb j (nx sc 0 (dot3 c.y (c.b a'))) else 0) / 9 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a' _; split_ifs <;> ring
    have e2 : ∑ a : Fin 3, cheb i (nx sc 0 (dot3 c.y (c.b a))) / 3 *
        (cheb j (nx sc 0 (dot3 c.y (c.b a))) / 3) * (1 - dot3 c.y (c.b a) ^ 2) ^ k =
        (∑ a : Fin 3, (1 - dot3 c.y (c.b a) ^ 2) ^ k *
          cheb i (nx sc 0 (dot3 c.y (c.b a))) * cheb j (nx sc 0 (dot3 c.y (c.b a)))) / 9 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
    rw [e1, e2]; push_cast; ring
  · by_cases hin : i < n1
    · simp only [bv3Parts, if_neg hjn, if_pos hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero]
      simp only [Sx3, Ox3, Cx3, if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
        avg_map, show c.samp 3 = c.sBO from rfl, hWqBO]
      rw [Cfg3.avg_sBO]
      simp only [crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num), show paL3.getD 3 0 = 0 from rfl,
        show pbL3.getD 3 0 = 1 from rfl, m3, cheb_zero, one_mul, mul_one, qBO]
      push_cast
      rw [Finset.sum_div, one_mul]
      have e1 : ∀ a : Fin 3,
          (∑ m : Fin 8, (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m)) k).1 *
            cheb i (nx sc 0 (dot3 c.y (c.b a))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m)))) / 24 =
          ∑ m : Fin 8, cheb i (nx sc 0 (dot3 c.y (c.b a))) / 3 *
            (cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m))) / 8) *
            (qreal (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m)) k).1 := by
        intro a; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _; ring
      rw [Finset.sum_congr rfl (fun a _ => e1 a)]; ring
    · simp only [bv3Parts, if_neg hjn, if_neg hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, partVal, zero_mul, mul_zero, Finset.sum_const_zero]
      simp only [Sx3, Ox3, Cx3, if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
        if_pos (show (1 : ℕ) < 10 by norm_num), if_pos (show (1 : ℕ) < 5 by norm_num), avg_map,
        show c.samp 4 = c.sOO from rfl, show c.samp 1 = c.sO from rfl, hWqOO, hWdO]
      simp only [zero_add]
      rw [dsum_split, Cfg3.avg_sOO, Cfg3.avg_sO]
      simp only [crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num), if_pos (show (1 : ℕ) < 2 by norm_num),
        show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl, m3, cheb_zero, one_mul, mul_one,
        qOO, dO, diagO]
      have e1 : ∑ m : Fin 8, ∑ m' : Fin 8,
          (if m' ≠ m then cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) / 8 *
            (cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) / 8) *
            (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 else 0) =
          (∑ m : Fin 8, ∑ m' : Fin 8,
            if m' ≠ m then (qreal (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m')) k).1 *
              cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m'))) else 0) / 64 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m' _; split_ifs <;> ring
      have e2 : ∑ m : Fin 8, cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) / 8 *
          (cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m))) / 8) * (1 - dot3 c.y (c.o m) ^ 2) ^ k =
          (∑ m : Fin 8, (1 - dot3 c.y (c.o m) ^ 2) ^ k *
            cheb (i - n1) (nx sc 1 (dot3 c.y (c.o m))) * cheb (j - n1) (nx sc 1 (dot3 c.y (c.o m)))) / 64 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _; ring
      rw [e1, e2]; push_cast; ring

theorem bv3_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (n1 k wdB wqBB wqBO wqOO wdO : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (2 * n1) (.gen P) = true)
    (hP : ∀ j < 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = bv3Parts n1 wdB wqBB wqBO wqOO wdO i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 0 2).su k)
    (hWqBB : W.getD wqBB [] = (uvt sc 0 0 2).q k)
    (hWqBO : W.getD wqBO [] = (uvt sc 0 1 3).q k)
    (hWqOO : W.getD wqOO [] = (uvt sc 1 1 4).q k)
    (hWdO : W.getD wdO [] = powN (uvt sc 1 1 4).su k) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) (2 * n1) := by
  intro v
  have hM : ∀ a ∈ range (2 * n1), ∀ b ∈ range (2 * n1),
      matOf rows cols (ext (yv3 sc nt c)) a b = G3bv sc c k n1 a b := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    unfold matOf; split_ifs with hab
    · exact bv3_entry sc h nt c hy W cols rows n1 k wdB wqBB wqBO wqOO wdO P hok hP
        hWdB hWqBB hWqBO hWqOO hWdO hab hb'
    · rw [bv3_entry sc h nt c hy W cols rows n1 k wdB wqBB wqBO wqOO wdO P hok hP
        hWdB hWqBB hWqBO hWqOO hWdO (by omega) ha', G3bv_symm]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => by rw [hM a ha b hb]))]
  exact gram_psd c.y hy.unitY (pts3 c) (unit_pts3 c hy) k (2 * n1) (fun a => alpha3 sc c n1 a) v

/-! ## 2. `joint_spherical:l` (`sph3_psd`) -/

theorem sph3_pos (l : ℕ) (hadd : Thomson.CapHigh.nrmM (Thomson.CapHigh.addM l) = [])
    (hw : ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m) {sc : Scheme} (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (v0 v1 v2 : ℝ) :
    0 ≤ v0 * v0 +
      2 * v0 * v1 * ((∑ a : Fin 3, (Pl (dot3 c.y (c.b a)) l).1) / 3) +
      v1 * v1 * ((∑ a : Fin 3, ∑ a' : Fin 3, (Pl (dot3 (c.b a) (c.b a')) l).1) / 9) +
      2 * v0 * v2 * ((∑ m : Fin 8, (Pl (dot3 c.y (c.o m)) l).1) / 8) +
      2 * v1 * v2 * ((∑ a : Fin 3, ∑ m : Fin 8, (Pl (dot3 (c.b a) (c.o m)) l).1) / 24) +
      v2 * v2 * ((∑ m : Fin 8, ∑ m' : Fin 8, (Pl (dot3 (c.o m) (c.o m')) l).1) / 64) := by
  let x : Fin 12 → V3 := Fin.cons c.y (pts3 c)
  let w : Fin 12 → ℝ := Fin.cons v0 (fun i : Fin 11 => if i.val < 3 then v1 / 3 else v2 / 8)
  have hu : ∀ i : Fin 12, dot3 (x i) (x i) = 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa [x] using hy.unitY
    · simpa [x] using unit_pts3 c hy j
  have h := Thomson.CapHigh.leg_wpos l hadd hw x hu w
  rw [Thomson.Cap7.dsum_cons (n := 11)] at h
  simp only [x, w, Fin.cons_zero, Fin.cons_succ, pev_legC, hy.unitY, Pl_one_fst] at h
  rw [sum11_38, sum11_38, sum11_38,
      Finset.sum_congr rfl (fun a _ => sum11_38 _),
      Finset.sum_congr rfl (fun m _ => sum11_38 _)] at h
  have wb : ∀ a : Fin 3, (if (Fin.castAdd 8 a).val < 3 then v1 / 3 else v2 / 8) = v1 / 3 :=
    fun a => if_pos a.isLt
  have wo : ∀ m : Fin 8, (if (Fin.natAdd 3 m).val < 3 then v1 / 3 else v2 / 8) = v2 / 8 :=
    fun m => if_neg (by simp [Fin.natAdd])
  simp only [pts3_b, pts3_o, wb, wo] at h
  have cyb : ∀ a : Fin 3, dot3 (c.b a) c.y = dot3 c.y (c.b a) := fun a => Thomson.StarInst7.dot3_comm _ _
  have cyo : ∀ m : Fin 8, dot3 (c.o m) c.y = dot3 c.y (c.o m) := fun m => Thomson.StarInst7.dot3_comm _ _
  have cbo : ∀ (m : Fin 8) (a : Fin 3), dot3 (c.o m) (c.b a) = dot3 (c.b a) (c.o m) :=
    fun m a => Thomson.StarInst7.dot3_comm _ _
  simp only [cyb, cyo, cbo] at h
  have e01 : ∑ a : Fin 3, v0 * (v1 / 3) * (Pl (dot3 c.y (c.b a)) l).1 =
      v0 * v1 * ((∑ a : Fin 3, (Pl (dot3 c.y (c.b a)) l).1) / 3) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  have e10 : ∑ a : Fin 3, v1 / 3 * v0 * (Pl (dot3 c.y (c.b a)) l).1 =
      v0 * v1 * ((∑ a : Fin 3, (Pl (dot3 c.y (c.b a)) l).1) / 3) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  have e02 : ∑ m : Fin 8, v0 * (v2 / 8) * (Pl (dot3 c.y (c.o m)) l).1 =
      v0 * v2 * ((∑ m : Fin 8, (Pl (dot3 c.y (c.o m)) l).1) / 8) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have e20 : ∑ m : Fin 8, v2 / 8 * v0 * (Pl (dot3 c.y (c.o m)) l).1 =
      v0 * v2 * ((∑ m : Fin 8, (Pl (dot3 c.y (c.o m)) l).1) / 8) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have e11 : ∑ a : Fin 3, ∑ a' : Fin 3, v1 / 3 * (v1 / 3) * (Pl (dot3 (c.b a) (c.b a')) l).1 =
      v1 * v1 * ((∑ a : Fin 3, ∑ a' : Fin 3, (Pl (dot3 (c.b a) (c.b a')) l).1) / 9) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _; ring
  have e12 : ∑ a : Fin 3, ∑ m : Fin 8, v1 / 3 * (v2 / 8) * (Pl (dot3 (c.b a) (c.o m)) l).1 =
      v1 * v2 * ((∑ a : Fin 3, ∑ m : Fin 8, (Pl (dot3 (c.b a) (c.o m)) l).1) / 24) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have e21 : ∑ m : Fin 8, ∑ a : Fin 3, v2 / 8 * (v1 / 3) * (Pl (dot3 (c.b a) (c.o m)) l).1 =
      v1 * v2 * ((∑ a : Fin 3, ∑ m : Fin 8, (Pl (dot3 (c.b a) (c.o m)) l).1) / 24) := by
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  have e22 : ∑ m : Fin 8, ∑ m' : Fin 8, v2 / 8 * (v2 / 8) * (Pl (dot3 (c.o m) (c.o m')) l).1 =
      v2 * v2 * ((∑ m : Fin 8, ∑ m' : Fin 8, (Pl (dot3 (c.o m) (c.o m')) l).1) / 64) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m' _; ring
  simp only [Finset.sum_add_distrib] at h
  linarith [h, e01, e10, e02, e20, e11, e12, e21, e22]

theorem sph3_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (l wo wlB wlO wlP : ℕ) (P : List (List (List Part)))
    (hadd : Thomson.CapHigh.nrmM (Thomson.CapHigh.addM l) = [])
    (hw : ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows 3 (.gen P) = true)
    (hP00 : (P.getD 0 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wo⟩])
    (hP01 : (P.getD 1 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wlB⟩])
    (hP11 : (P.getD 1 []).getD 1 [] = [⟨1 / 3, 0, (0, 0, 0), (0, 0, 0), wo⟩, ⟨2 / 3, 2, (0, 0, 0), (0, 0, 0), wlP⟩])
    (hP02 : (P.getD 2 []).getD 0 [] = [⟨1, 1, (0, 0, 0), (0, 0, 0), wlO⟩])
    (hP12 : (P.getD 2 []).getD 1 [] = [⟨1, 3, (0, 0, 0), (0, 0, 0), wlP⟩])
    (hP22 : (P.getD 2 []).getD 2 [] = [⟨1 / 8, 1, (0, 0, 0), (0, 0, 0), wo⟩, ⟨7 / 8, 4, (0, 0, 0), (0, 0, 0), wlP⟩])
    (hWo : W.getD wo [] = one3)
    (hWB : W.getD wlB [] = (legS (crd3 sc 0 0) l).1)
    (hWO : W.getD wlO [] = (legS (crd3 sc 1 0) l).1)
    (hWP : W.getD wlP [] = (legS (crd3 sc 2 2) l).1) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) 3 := by
  have hm := momsem3 sc h nt c hy.good
  have hc3 : crd3 sc 3 2 = crd3 sc 2 2 := by unfold crd3; rw [h.cst3]
  have hc4 : crd3 sc 4 2 = crd3 sc 2 2 := by unfold crd3; rw [h.cst4]
  have hLB : ∀ a : Fin 3, ev3 (legS (crd3 sc 0 0) l).1 (nx sc 0 (dot3 c.y (c.b a))) 0 0 =
      (Pl (dot3 c.y (c.b a)) l).1 :=
    fun a => (ev3_legS _ _ _ _ _ (ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)) l).1
  have hLO : ∀ m : Fin 8, ev3 (legS (crd3 sc 1 0) l).1 (nx sc 1 (dot3 c.y (c.o m))) 0 0 =
      (Pl (dot3 c.y (c.o m)) l).1 :=
    fun m => (ev3_legS _ _ _ _ _ (ev3_crd3 sc 1 0 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)) l).1
  have hLBB : ∀ a a' : Fin 3, ev3 (legS (crd3 sc 2 2) l).1 (nx sc 0 (dot3 c.y (c.b a)))
      (nx sc 0 (dot3 c.y (c.b a'))) (nx sc 2 (dot3 (c.b a) (c.b a'))) = (Pl (dot3 (c.b a) (c.b a')) l).1 :=
    fun a a' => (ev3_legS _ _ _ _ _ (uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num) _ _ _).2.2 l).1
  have hLBO : ∀ (a : Fin 3) (m : Fin 8), ev3 (legS (crd3 sc 2 2) l).1 (nx sc 0 (dot3 c.y (c.b a)))
      (nx sc 1 (dot3 c.y (c.o m))) (nx sc 3 (dot3 (c.b a) (c.o m))) = (Pl (dot3 (c.b a) (c.o m)) l).1 := by
    intro a m; rw [← hc3]
    exact (ev3_legS _ _ _ _ _ (uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num) _ _ _).2.2 l).1
  have hLOO : ∀ m m' : Fin 8, ev3 (legS (crd3 sc 2 2) l).1 (nx sc 1 (dot3 c.y (c.o m)))
      (nx sc 1 (dot3 c.y (c.o m'))) (nx sc 4 (dot3 (c.o m) (c.o m'))) = (Pl (dot3 (c.o m) (c.o m')) l).1 := by
    intro m m'; rw [← hc4]
    exact (ev3_legS _ _ _ _ _ (uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num) _ _ _).2.2 l).1
  set X := fun r => ext (yv3 sc nt c) (cols.getD r 0)
  have e00 : rval (rowAt rows 0 0) X = 1 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (le_refl 0) (by norm_num)]
    simp only [BSpec.parts, hP00, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 0 = c.sB from rfl, hWo, Cfg3.avg_sB, m3, cheb_zero, mul_one, ev3_one]; norm_num
  have e01 : rval (rowAt rows 0 1) X = (∑ a : Fin 3, (Pl (dot3 c.y (c.b a)) l).1) / 3 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (by norm_num) (by norm_num)]
    simp only [BSpec.parts, hP01, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 0 = c.sB from rfl, crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), hWB, Cfg3.avg_sB,
      m3, cheb_zero, mul_one, one_mul, hLB]; push_cast; ring
  have e11 : rval (rowAt rows 1 1) X = (∑ a : Fin 3, ∑ a' : Fin 3, (Pl (dot3 (c.b a) (c.b a')) l).1) / 9 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (le_refl 1) (by norm_num)]
    simp only [BSpec.parts, hP11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
      if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 0 = c.sB from rfl, show c.samp 2 = c.sBB from rfl, crdG3,
      if_neg (show ¬ (2 : ℕ) < 2 by norm_num), show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
      hWo, hWP, Cfg3.avg_sB, Cfg3.avg_sBB, m3, cheb_zero, mul_one, one_mul, ev3_one, hLBB]
    rw [dsum_split (fun a a' : Fin 3 => (Pl (dot3 (c.b a) (c.b a')) l).1)]
    simp only [hy.unitB, Pl_one_fst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have e02 : rval (rowAt rows 0 2) X = (∑ m : Fin 8, (Pl (dot3 c.y (c.o m)) l).1) / 8 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (by norm_num) (by norm_num)]
    simp only [BSpec.parts, hP02, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (1 : ℕ) < 10 by norm_num), if_pos (show (1 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 1 = c.sO from rfl, crdG3, if_pos (show (1 : ℕ) < 2 by norm_num), hWO, Cfg3.avg_sO,
      m3, cheb_zero, mul_one, one_mul, hLO]; push_cast; ring
  have e12 : rval (rowAt rows 1 2) X = (∑ a : Fin 3, ∑ m : Fin 8, (Pl (dot3 (c.b a) (c.o m)) l).1) / 24 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (by norm_num) (by norm_num)]
    simp only [BSpec.parts, hP12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 3 = c.sBO from rfl, crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
      show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl, hWP, Cfg3.avg_sBO,
      m3, cheb_zero, mul_one, one_mul, hLBO]; push_cast; ring
  have e22 : rval (rowAt rows 2 2) X = (∑ m : Fin 8, ∑ m' : Fin 8, (Pl (dot3 (c.o m) (c.o m')) l).1) / 64 := by
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ hm W cols rows 3 _ hok (le_refl 2) (by norm_num)]
    simp only [BSpec.parts, hP22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
      Sx3, Ox3, Cx3, if_pos (show (1 : ℕ) < 10 by norm_num), if_pos (show (1 : ℕ) < 5 by norm_num),
      if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 1 = c.sO from rfl, show c.samp 4 = c.sOO from rfl, crdG3,
      if_pos (show (1 : ℕ) < 2 by norm_num), if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
      show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
      hWo, hWP, Cfg3.avg_sO, Cfg3.avg_sOO, m3, cheb_zero, mul_one, one_mul, ev3_one, hLOO]
    rw [dsum_split (fun m m' : Fin 8 => (Pl (dot3 (c.o m) (c.o m')) l).1)]
    simp only [hy.unitO, Pl_one_fst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  intro v
  have key := sph3_pos l hadd hw c hy (v 0) (v 1) (v 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold matOf
  simp only [le_refl, if_true, show (0 : ℕ) ≤ 1 by norm_num, show (0 : ℕ) ≤ 2 by norm_num,
    show (1 : ℕ) ≤ 2 by norm_num, show ¬ (1 : ℕ) ≤ 0 by norm_num, show ¬ (2 : ℕ) ≤ 0 by norm_num,
    show ¬ (2 : ℕ) ≤ 1 by norm_num, if_false]
  change 0 ≤ v 0 * rval (rowAt rows 0 0) X * v 0 + v 0 * rval (rowAt rows 0 1) X * v 1 +
      v 0 * rval (rowAt rows 0 2) X * v 2 +
      (v 1 * rval (rowAt rows 0 1) X * v 0 + v 1 * rval (rowAt rows 1 1) X * v 1 +
        v 1 * rval (rowAt rows 1 2) X * v 2) +
      (v 2 * rval (rowAt rows 0 2) X * v 0 + v 2 * rval (rowAt rows 1 2) X * v 1 +
        v 2 * rval (rowAt rows 2 2) X * v 2)
  rw [e00, e01, e11, e02, e12, e22]
  linarith [key]

/-! ## 3. `pivB_psd` (`native3:polar:B:k` with `nP = 0` & `joint_physical_pivot:B:k` with `nP = h + 1 - k`) -/

def uvtPBB (sc : Scheme) : UVT := ⟨crd3 sc 0 0, crd3 sc 2 2, crd3 sc 0 1⟩
def uvtPBO (sc : Scheme) : UVT := ⟨crd3 sc 0 0, crd3 sc 3 2, crd3 sc 1 1⟩
def uvtPOB (sc : Scheme) : UVT := ⟨crd3 sc 1 1, crd3 sc 3 2, crd3 sc 0 0⟩
def uvtPOO (sc : Scheme) : UVT := ⟨crd3 sc 1 0, crd3 sc 4 2, crd3 sc 1 1⟩
def uvtQyzx (sc : Scheme) : UVT := ⟨crd3 sc 2 1, crd3 sc 2 2, crd3 sc 2 0⟩
def uvtQxzy (sc : Scheme) : UVT := ⟨crd3 sc 2 0, crd3 sc 2 2, crd3 sc 2 1⟩
def uvtT2 (sc : Scheme) : UVT := ⟨crd3 sc 2 2, one3, one3⟩

theorem su_t2_val (sc : Scheme) (h : SC3 sc) (x y t : ℝ) :
    ev3 (uvtT2 sc).su x y (nx sc 2 t) = 1 - t ^ 2 := by
  have hu : ev3 (uvtT2 sc).u x y (nx sc 2 t) = t :=
    ev3_crd3 sc 2 2 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
  simp only [UVT.su, ev3_linN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN, ev3_one, hu]
  push_cast; ring

def pivBParts (nP n1 wdB wpBB wpBO wQ wdT i j : ℕ) : List Part :=
  if j < nP then
    [⟨1, 0, (i, 0, 0), (j, 0, 0), wdB⟩]
  else if j < nP + n1 then
    if i < nP then
      [⟨1, 2, (i, 0, 0), (0, 0, j - nP), wpBB⟩]
    else
      [⟨1 / 2, 10, (i - nP, 0, 0), (0, j - nP, 0), wQ⟩,
       ⟨1 / 2, 2, (0, 0, i - nP), (0, 0, j - nP), wdT⟩]
  else
    if i < nP then
      [⟨1, 3, (i, 0, 0), (0, 0, j - (nP + n1)), wpBO⟩]
    else if i < nP + n1 then
      [⟨1, 11, (i - nP, 0, 0), (0, j - (nP + n1), 0), wQ⟩]
    else
      [⟨7 / 8, 12, (i - (nP + n1), 0, 0), (0, j - (nP + n1), 0), wQ⟩,
       ⟨1 / 8, 3, (0, 0, i - (nP + n1)), (0, 0, j - (nP + n1)), wdT⟩]

noncomputable def ptsB (c : Cfg3) : Fin 12 → V3 := Fin.cons c.y (pts3 c)

noncomputable def alphaPivB (sc : Scheme) (c : Cfg3) (a0 : Fin 3) (nP n1 j : ℕ) : Fin 12 → ℝ :=
  Fin.cons (if j < nP then cheb j (nx sc 0 (dot3 c.y (c.b a0))) else 0)
    (fun idx : Fin 11 =>
      if h : idx.val < 3 then
        let a : Fin 3 := ⟨idx.val, h⟩
        if a ≠ a0 then
          if nP ≤ j ∧ j < nP + n1 then cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a))) / 2 else 0
        else 0
      else
        let m : Fin 8 := ⟨idx.val - 3, by omega⟩
        if nP + n1 ≤ j then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m))) / 8 else 0)

theorem alphaPivB_b (sc : Scheme) (c : Cfg3) (a0 : Fin 3) (nP n1 j : ℕ) (a : Fin 3) :
    alphaPivB sc c a0 nP n1 j (Fin.succ (Fin.castAdd 8 a)) =
      if a ≠ a0 then
        (if nP ≤ j ∧ j < nP + n1 then cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a))) / 2 else 0)
      else 0 := by
  unfold alphaPivB; simp [a.isLt]

theorem alphaPivB_o (sc : Scheme) (c : Cfg3) (a0 : Fin 3) (nP n1 j : ℕ) (m : Fin 8) :
    alphaPivB sc c a0 nP n1 j (Fin.succ (Fin.natAdd 3 m)) =
      if nP + n1 ≤ j then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m))) / 8 else 0 := by
  unfold alphaPivB
  rw [Fin.cons_succ]
  simp only [Fin.val_natAdd]
  rw [dif_neg (by omega)]
  simp

noncomputable def GpivB (sc : Scheme) (c : Cfg3) (k nP n1 i j : ℕ) : ℝ :=
  (∑ a0 : Fin 3, ∑ s1 : Fin 12, ∑ s2 : Fin 12,
    alphaPivB sc c a0 nP n1 i s1 * alphaPivB sc c a0 nP n1 j s2 *
      (qreal (dot3 (c.b a0) (ptsB c s1)) (dot3 (c.b a0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) / 3

theorem GpivB_symm (sc : Scheme) (c : Cfg3) (k nP n1 i j : ℕ) :
    GpivB sc c k nP n1 i j = GpivB sc c k nP n1 j i := by
  unfold GpivB; congr 1
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s1 _; apply Finset.sum_congr rfl; intro s2 _
  rw [Thomson.StarInst7.qreal_symm, Thomson.StarInst7.dot3_comm (ptsB c s2) (ptsB c s1)]; ring

theorem pivB_entry (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (nP n1 k wdB wpBB wpBO wQ wdT : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (nP + 2 * n1) (.gen P) = true)
    (hP : ∀ j < nP + 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = pivBParts nP n1 wdB wpBB wpBO wQ wdT i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 0 2).su k)
    (hWpBB : W.getD wpBB [] = (uvtPBB sc).q k)
    (hWpBO : W.getD wpBO [] = (uvtPBO sc).q k)
    (hWQ : W.getD wQ [] = (uvt sc 2 2 2).q k)
    (hWdT : W.getD wdT [] = powN (uvtT2 sc).su k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < nP + 2 * n1) :
    rval (rowAt rows i j) (fun r => ext (yv3 sc nt c) (cols.getD r 0)) = GpivB sc c k nP n1 i j := by
  rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
        W cols rows _ _ hok hij hj]
  simp only [BSpec.parts, hP j hj i hij]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have dB : ∀ a0 : Fin 3, ev3 (powN (uvt sc 0 0 2).su k) (nx sc 0 (dot3 c.y (c.b a0))) 0 0 =
      (1 - dot3 c.y (c.b a0) ^ 2) ^ k :=
    fun a0 => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 0 0 2 (h.pos 0 (by norm_num)).1 _) k
  have pBB : ∀ a0 a : Fin 3, ev3 ((uvtPBB sc).q k) (nx sc 0 (dot3 c.y (c.b a0)))
      (nx sc 0 (dot3 c.y (c.b a))) (nx sc 2 (dot3 (c.b a0) (c.b a))) =
      (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.b a)) (dot3 c.y (c.b a)) k).1 := by
    intro a0 a
    have hu : ev3 (uvtPBB sc).u (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 0 (dot3 c.y (c.b a)))
        (nx sc 2 (dot3 (c.b a0) (c.b a))) = dot3 (c.b a0) c.y := by
      rw [Thomson.StarInst7.dot3_comm]; exact ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtPBB sc).v (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 0 (dot3 c.y (c.b a)))
        (nx sc 2 (dot3 (c.b a0) (c.b a))) = dot3 (c.b a0) (c.b a) :=
      ev3_crd3 sc 2 2 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtPBB sc).t (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 0 (dot3 c.y (c.b a)))
        (nx sc 2 (dot3 (c.b a0) (c.b a))) = dot3 c.y (c.b a) :=
      ev3_crd3 sc 0 1 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtPBB sc) _ _ _ _ _ _ hu hv ht k).1
  have pBO : ∀ (a0 : Fin 3) (m : Fin 8), ev3 ((uvtPBO sc).q k) (nx sc 0 (dot3 c.y (c.b a0)))
      (nx sc 1 (dot3 c.y (c.o m))) (nx sc 3 (dot3 (c.b a0) (c.o m))) =
      (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.o m)) (dot3 c.y (c.o m)) k).1 := by
    intro a0 m
    have hu : ev3 (uvtPBO sc).u (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 3 (dot3 (c.b a0) (c.o m))) = dot3 (c.b a0) c.y := by
      rw [Thomson.StarInst7.dot3_comm]; exact ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtPBO sc).v (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 3 (dot3 (c.b a0) (c.o m))) = dot3 (c.b a0) (c.o m) :=
      ev3_crd3 sc 3 2 (h.pos 3 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtPBO sc).t (nx sc 0 (dot3 c.y (c.b a0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 3 (dot3 (c.b a0) (c.o m))) = dot3 c.y (c.o m) :=
      ev3_crd3 sc 1 1 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtPBO sc) _ _ _ _ _ _ hu hv ht k).1
  have qTr : ∀ u v w : V3, ev3 ((uvt sc 2 2 2).q k) (nx sc 2 (dot3 u v)) (nx sc 2 (dot3 u w)) (nx sc 2 (dot3 v w)) =
      (qreal (dot3 u v) (dot3 u w) (dot3 v w) k).1 := by
    intro u v w
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
      (dot3 u v) (dot3 u w) (dot3 v w)
    exact (ev3_qpair (uvt sc 2 2 2) _ _ _ _ _ _ hu hv ht k).1
  have dT : ∀ x y t : ℝ, ev3 (powN (uvtT2 sc).su k) x y (nx sc 2 t) = (1 - t ^ 2) ^ k :=
    fun x y t => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_t2_val sc h x y t) k
  unfold GpivB
  have h12 : ∀ a0 : Fin 3,
      (∑ s1 : Fin 12, ∑ s2 : Fin 12, alphaPivB sc c a0 nP n1 i s1 * alphaPivB sc c a0 nP n1 j s2 *
        (qreal (dot3 (c.b a0) (ptsB c s1)) (dot3 (c.b a0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) =
      (let ay := fun r => if r < nP then cheb r (nx sc 0 (dot3 c.y (c.b a0))) else 0
       let ab := fun r (a : Fin 3) => if a ≠ a0 then (if nP ≤ r ∧ r < nP + n1 then cheb (r - nP) (nx sc 2 (dot3 (c.b a0) (c.b a))) / 2 else 0) else 0
       let ao := fun r (m : Fin 8) => if nP + n1 ≤ r then cheb (r - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m))) / 8 else 0
       ay i * ay j * (1 - dot3 c.y (c.b a0) ^ 2) ^ k +
       (∑ a : Fin 3, ay i * ab j a * (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.b a)) (dot3 c.y (c.b a)) k).1) +
       (∑ m : Fin 8, ay i * ao j m * (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.o m)) (dot3 c.y (c.o m)) k).1) +
       (∑ a : Fin 3, ab i a * ay j * (qreal (dot3 (c.b a0) (c.b a)) (dot3 (c.b a0) c.y) (dot3 (c.b a) c.y) k).1) +
       (∑ m : Fin 8, ao i m * ay j * (qreal (dot3 (c.b a0) (c.o m)) (dot3 (c.b a0) c.y) (dot3 (c.o m) c.y) k).1) +
       (∑ a1 : Fin 3, ∑ a2 : Fin 3, ab i a1 * ab j a2 * (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1) +
       (∑ a1 : Fin 3, ∑ m2 : Fin 8, ab i a1 * ao j m2 * (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1) +
       (∑ m1 : Fin 8, ∑ a2 : Fin 3, ao i m1 * ab j a2 * (qreal (dot3 (c.b a0) (c.o m1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.o m1) (c.b a2)) k).1) +
       (∑ m1 : Fin 8, ∑ m2 : Fin 8, ao i m1 * ao j m2 * (qreal (dot3 (c.b a0) (c.o m1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1)) := by
    intro a0
    rw [Thomson.Cap7.dsum_cons (n := 11)]
    simp only [ptsB, Fin.cons_zero, Fin.cons_succ]
    rw [show alphaPivB sc c a0 nP n1 i 0 = (if i < nP then cheb i (nx sc 0 (dot3 c.y (c.b a0))) else 0) from rfl,
        show alphaPivB sc c a0 nP n1 j 0 = (if j < nP then cheb j (nx sc 0 (dot3 c.y (c.b a0))) else 0) from rfl]
    rw [sum11_38, sum11_38, sum11_38,
        Finset.sum_congr rfl (fun a _ => sum11_38 _),
        Finset.sum_congr rfl (fun m _ => sum11_38 _)]
    simp only [alphaPivB_b, alphaPivB_o, pts3_b, pts3_o, hy.unitY,
      Thomson.StarInst7.dot3_comm (c.b a0) c.y,
      (Thomson.StarInst7.qreal_diag (dot3 c.y (c.b a0)) k).1,
      Finset.sum_add_distrib]
    ring
  simp_rw [h12]
  by_cases hjP : j < nP
  · -- Case 1: P x P (i <= j < nP)
    have hiP : i < nP := lt_of_le_of_lt hij hjP
    simp only [pivBParts, if_pos hjP, if_pos hiP,
      show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
      show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
      if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
      Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 0 = c.sB from rfl, crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), hWdB, Cfg3.avg_sB,
      m3, cheb_zero, one_mul, mul_one, dB]
    push_cast; rw [one_mul]
    rw [Finset.sum_div, Finset.sum_div]; apply Finset.sum_congr rfl; intro a0 _; ring
  · by_cases hjB : j < nP + n1
    · have hjB' : nP ≤ j ∧ j < nP + n1 := ⟨by omega, hjB⟩
      by_cases hiP : i < nP
      · -- Case 2: P x B
        simp only [pivBParts, if_neg hjP, if_pos hjB, if_pos hiP, if_pos hjB',
          show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
          if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num), avg_map,
          show c.samp 2 = c.sBB from rfl, crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
          show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl, hWpBB, Cfg3.avg_sBB,
          m3, cheb_zero, one_mul, mul_one, pBB]
        push_cast; rw [one_mul]
        have e : ∀ a0 : Fin 3,
            (∑ a : Fin 3, cheb i (nx sc 0 (dot3 c.y (c.b a0))) *
              (if a ≠ a0 then cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a))) / 2 else 0) *
              (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.b a)) (dot3 c.y (c.b a)) k).1) =
            (∑ a : Fin 3, if a ≠ a0 then
              (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.b a)) (dot3 c.y (c.b a)) k).1 *
              cheb i (nx sc 0 (dot3 c.y (c.b a0))) * cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a))) else 0) / 2 := by
          intro a0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
        simp_rw [e, ← Finset.sum_div]; ring
      · -- Case 3: B x B
        have hiB' : nP ≤ i ∧ i < nP + n1 := ⟨by omega, lt_of_le_of_lt hij hjB⟩
        simp only [pivBParts, if_neg hjP, if_pos hjB, if_neg hiP, if_pos hiB', if_pos hjB',
          show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
          if_false, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_neg (show ¬ (10 : ℕ) < 10 by norm_num), if_neg (show ¬ (10 : ℕ) < 5 by norm_num),
          if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num), avg_map,
          show c.tsamp 0 = c.sBBB from rfl, show c.samp 2 = c.sBB from rfl,
          crdTr, crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
          show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
          hWQ, hWdT, Cfg3.avg_sBBB, Cfg3.avg_sBB, m3, cheb_zero, one_mul, mul_one, qTr, dT]
        have esplit : ∀ a0 : Fin 3,
            (∑ a1 : Fin 3, ∑ a2 : Fin 3,
              (if a1 ≠ a0 then cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) / 2 else 0) *
              (if a2 ≠ a0 then cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a2))) / 2 else 0) *
              (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1) =
            (∑ a1 : Fin 3, ∑ a2 : Fin 3, if a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 then
              (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a2))) else 0) / 4 +
            (∑ a1 : Fin 3, if a1 ≠ a0 then
              (1 - dot3 (c.b a0) (c.b a1) ^ 2) ^ k *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) else 0) / 4 := by
          intro a0
          have h1 : ∀ a1 a2 : Fin 3,
              (if a1 ≠ a0 then cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) / 2 else 0) *
              (if a2 ≠ a0 then cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a2))) / 2 else 0) *
              (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 =
              if a1 ≠ a0 ∧ a2 ≠ a0 then
                ((qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 *
                  cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) *
                  cheb (j - nP) (nx sc 2 (dot3 (c.b a0) (c.b a2)))) / 4 else 0 := by
            intro a1 a2; by_cases h1 : a1 ≠ a0 <;> by_cases h2 : a2 ≠ a0 <;> simp [h1, h2] <;> ring
          simp_rw [h1]
          rw [dsum_ne_split a0]
          congr 1
          · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a2 _; split_ifs <;> ring
          · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            rw [hy.unitB a1, (Thomson.StarInst7.qreal_diag _ k).1]; split_ifs <;> ring
        simp_rw [esplit, Finset.sum_add_distrib, ← Finset.sum_div]; push_cast; ring
    · have hjO : nP + n1 ≤ j := by omega
      by_cases hiP : i < nP
      · -- Case 4: P x O
        simp only [pivBParts, if_neg hjP, if_neg hjB, if_pos hiP, if_pos hjO,
          show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
          show ¬ (nP + n1 ≤ i) by omega,
          if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num), avg_map,
          show c.samp 3 = c.sBO from rfl, crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
          show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl, hWpBO, Cfg3.avg_sBO,
          m3, cheb_zero, one_mul, mul_one]
        simp_rw [pBO, nx3]
        push_cast; rw [one_mul]
        have e : ∀ a0 : Fin 3,
            (∑ m : Fin 8, cheb i (nx sc 0 (dot3 c.y (c.b a0))) *
              (cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m))) / 8) *
              (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.o m)) (dot3 c.y (c.o m)) k).1) =
            (∑ m : Fin 8, (qreal (dot3 (c.b a0) c.y) (dot3 (c.b a0) (c.o m)) (dot3 c.y (c.o m)) k).1 *
              cheb i (nx sc 0 (dot3 c.y (c.b a0))) *
              cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m)))) / 8 := by
          intro a0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _; ring
        simp_rw [e, ← Finset.sum_div]; ring
      · by_cases hiB : i < nP + n1
        · -- Case 5: B x O
          have hiB' : nP ≤ i ∧ i < nP + n1 := ⟨by omega, hiB⟩
          simp only [pivBParts, if_neg hjP, if_neg hjB, if_neg hiP, if_pos hiB, if_pos hiB', if_pos hjO,
            show ¬ (nP ≤ j ∧ j < nP + n1) by omega, show ¬ (nP + n1 ≤ i) by omega,
            if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
            Sx3, Ox3, Cx3, if_neg (show ¬ (11 : ℕ) < 10 by norm_num), if_neg (show ¬ (11 : ℕ) < 5 by norm_num),
            show c.tsamp 1 = c.sBBO from rfl, crdTr, hWQ, Cfg3.avg_sBBO, m3, cheb_zero, one_mul, mul_one, qTr]
          push_cast; rw [one_mul]
          have e : ∀ a0 : Fin 3,
              (∑ a1 : Fin 3, ∑ m2 : Fin 8,
                (if a1 ≠ a0 then cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) / 2 else 0) *
                (cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m2))) / 8) *
                (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1) =
              (∑ a1 : Fin 3, if a1 ≠ a0 then ∑ m2 : Fin 8,
                (qreal (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1 *
                cheb (i - nP) (nx sc 2 (dot3 (c.b a0) (c.b a1))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m2))) else 0) / 16 := by
            intro a0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            by_cases ha1 : a1 ≠ a0
            · simp only [if_pos ha1]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m2 _; ring
            · simp [ha1]
          simp_rw [e, ← Finset.sum_div]; ring
        · -- Case 6: O x O
          have hiO : nP + n1 ≤ i := by omega
          simp only [pivBParts, if_neg hjP, if_neg hjB, if_neg hiP, if_neg hiB, if_pos hiO, if_pos hjO,
            show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
            if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
            Sx3, Ox3, Cx3, if_neg (show ¬ (12 : ℕ) < 10 by norm_num), if_neg (show ¬ (12 : ℕ) < 5 by norm_num),
            if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num), avg_map,
            show c.tsamp 2 = c.sBOO from rfl, show c.samp 3 = c.sBO from rfl,
            crdTr, crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
            show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
            hWQ, hWdT, Cfg3.avg_sBOO, Cfg3.avg_sBO, m3, cheb_zero, one_mul, mul_one, qTr, nx3, dT]
          have esplit : ∀ a0 : Fin 3,
              (∑ m1 : Fin 8, ∑ m2 : Fin 8,
                (cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m1))) / 8) *
                (cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m2))) / 8) *
                (qreal (dot3 (c.b a0) (c.o m1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1) =
              (∑ m1 : Fin 8, ∑ m2 : Fin 8, if m2 ≠ m1 then
                (qreal (dot3 (c.b a0) (c.o m1)) (dot3 (c.b a0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1 *
                cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m1))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m2))) else 0) / 64 +
              (∑ m1 : Fin 8, (1 - dot3 (c.b a0) (c.o m1) ^ 2) ^ k *
                cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m1))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.b a0) (c.o m1)))) / 64 := by
            intro a0
            rw [dsum_split]
            congr 1
            · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m1 _
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m2 _; split_ifs <;> ring
            · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m1 _
              rw [hy.unitO m1, (Thomson.StarInst7.qreal_diag _ k).1]; ring
          simp_rw [esplit, Finset.sum_add_distrib, ← Finset.sum_div]; push_cast; ring

theorem pivB_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (nP n1 k wdB wpBB wpBO wQ wdT : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (nP + 2 * n1) (.gen P) = true)
    (hP : ∀ j < nP + 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = pivBParts nP n1 wdB wpBB wpBO wQ wdT i j)
    (hWdB : W.getD wdB [] = powN (uvt sc 0 0 2).su k)
    (hWpBB : W.getD wpBB [] = (uvtPBB sc).q k)
    (hWpBO : W.getD wpBO [] = (uvtPBO sc).q k)
    (hWQ : W.getD wQ [] = (uvt sc 2 2 2).q k)
    (hWdT : W.getD wdT [] = powN (uvtT2 sc).su k) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) (nP + 2 * n1) := by
  intro v
  have hM : ∀ a ∈ range (nP + 2 * n1), ∀ b ∈ range (nP + 2 * n1),
      matOf rows cols (ext (yv3 sc nt c)) a b = GpivB sc c k nP n1 a b := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    unfold matOf; split_ifs with hab
    · exact pivB_entry sc h nt c hy W cols rows nP n1 k wdB wpBB wpBO wQ wdT P hok hP
        hWdB hWpBB hWpBO hWQ hWdT hab hb'
    · rw [pivB_entry sc h nt c hy W cols rows nP n1 k wdB wpBB wpBO wQ wdT P hok hP
        hWdB hWpBB hWpBO hWQ hWdT (by omega) ha', GpivB_symm]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => by rw [hM a ha b hb]))]
  have hptsB : ∀ idx : Fin 12, dot3 (ptsB c idx) (ptsB c idx) = 1 := by
    intro idx; refine Fin.cases ?_ (fun j => ?_) idx
    · simpa [ptsB] using hy.unitY
    · simpa [ptsB] using unit_pts3 c hy j
  have hswap : ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1),
      v a * GpivB sc c k nP n1 a b * v b =
      (∑ a0 : Fin 3, ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1),
        v a * (∑ s1 : Fin 12, ∑ s2 : Fin 12,
          alphaPivB sc c a0 nP n1 a s1 * alphaPivB sc c a0 nP n1 b s2 *
          (qreal (dot3 (c.b a0) (ptsB c s1)) (dot3 (c.b a0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) *
        v b) / 3 := by
    unfold GpivB
    rw [Finset.sum_div]
    calc _ = ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1), ∑ a0 : Fin 3,
          (v a * (∑ s1 : Fin 12, ∑ s2 : Fin 12,
            alphaPivB sc c a0 nP n1 a s1 * alphaPivB sc c a0 nP n1 b s2 *
            (qreal (dot3 (c.b a0) (ptsB c s1)) (dot3 (c.b a0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) *
          v b) / 3 := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a0 _; ring
      _ = ∑ a ∈ range (nP + 2 * n1), ∑ a0 : Fin 3, ∑ b ∈ range (nP + 2 * n1), _ := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a0 : Fin 3, ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1), _ := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro a0 _; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_div]
  rw [hswap]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro a0 _
  exact gram_psd (c.b a0) (hy.unitB a0) (ptsB c) hptsB k (nP + 2 * n1) (fun a => alphaPivB sc c a0 nP n1 a) v

/-! ## 4. `pivO_psd` (`native3:polar:O:k` with `nP = 0` & `joint_physical_pivot:O:k` with `nP = h + 1 - k`) -/

def pivOParts (nP n1 wdO wpOB wpOO wQyzx wQxzy wQ wdT i j : ℕ) : List Part :=
  if j < nP then
    [⟨1, 1, (i, 0, 0), (j, 0, 0), wdO⟩]
  else if j < nP + n1 then
    if i < nP then
      [⟨1, 3, (0, i, 0), (0, 0, j - nP), wpOB⟩]
    else
      [⟨2 / 3, 11, (0, i - nP, 0), (0, 0, j - nP), wQyzx⟩,
       ⟨1 / 3, 3, (0, 0, i - nP), (0, 0, j - nP), wdT⟩]
  else
    if i < nP then
      [⟨1, 4, (i, 0, 0), (0, 0, j - (nP + n1)), wpOO⟩]
    else if i < nP + n1 then
      [⟨1, 12, (i - nP, 0, 0), (0, 0, j - (nP + n1)), wQxzy⟩]
    else
      [⟨6 / 7, 13, (i - (nP + n1), 0, 0), (0, j - (nP + n1), 0), wQ⟩,
       ⟨1 / 7, 4, (0, 0, i - (nP + n1)), (0, 0, j - (nP + n1)), wdT⟩]

noncomputable def alphaPivO (sc : Scheme) (c : Cfg3) (m0 : Fin 8) (nP n1 j : ℕ) : Fin 12 → ℝ :=
  Fin.cons (if j < nP then cheb j (nx sc 1 (dot3 c.y (c.o m0))) else 0)
    (fun idx : Fin 11 =>
      if h : idx.val < 3 then
        let a : Fin 3 := ⟨idx.val, h⟩
        if nP ≤ j ∧ j < nP + n1 then cheb (j - nP) (nx sc 2 (dot3 (c.b a) (c.o m0))) / 3 else 0
      else
        let m : Fin 8 := ⟨idx.val - 3, by omega⟩
        if m ≠ m0 then
          if nP + n1 ≤ j then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m))) / 7 else 0
        else 0)

theorem alphaPivO_b (sc : Scheme) (c : Cfg3) (m0 : Fin 8) (nP n1 j : ℕ) (a : Fin 3) :
    alphaPivO sc c m0 nP n1 j (Fin.succ (Fin.castAdd 8 a)) =
      if nP ≤ j ∧ j < nP + n1 then cheb (j - nP) (nx sc 2 (dot3 (c.b a) (c.o m0))) / 3 else 0 := by
  unfold alphaPivO; simp [a.isLt]

theorem alphaPivO_o (sc : Scheme) (c : Cfg3) (m0 : Fin 8) (nP n1 j : ℕ) (m : Fin 8) :
    alphaPivO sc c m0 nP n1 j (Fin.succ (Fin.natAdd 3 m)) =
      if m ≠ m0 then
        (if nP + n1 ≤ j then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m))) / 7 else 0)
      else 0 := by
  unfold alphaPivO
  rw [Fin.cons_succ]
  simp only [Fin.val_natAdd]
  rw [dif_neg (by omega)]
  simp [Nat.add_sub_cancel_left, Fin.eta]

noncomputable def GpivO (sc : Scheme) (c : Cfg3) (k nP n1 i j : ℕ) : ℝ :=
  (∑ m0 : Fin 8, ∑ s1 : Fin 12, ∑ s2 : Fin 12,
    alphaPivO sc c m0 nP n1 i s1 * alphaPivO sc c m0 nP n1 j s2 *
      (qreal (dot3 (c.o m0) (ptsB c s1)) (dot3 (c.o m0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) / 8

theorem GpivO_symm (sc : Scheme) (c : Cfg3) (k nP n1 i j : ℕ) :
    GpivO sc c k nP n1 i j = GpivO sc c k nP n1 j i := by
  unfold GpivO; congr 1
  apply Finset.sum_congr rfl; intro m0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s1 _; apply Finset.sum_congr rfl; intro s2 _
  rw [Thomson.StarInst7.qreal_symm, Thomson.StarInst7.dot3_comm (ptsB c s2) (ptsB c s1)]; ring

theorem pivO_entry (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (nP n1 k wdO wpOB wpOO wQyzx wQxzy wQ wdT : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (nP + 2 * n1) (.gen P) = true)
    (hP : ∀ j < nP + 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = pivOParts nP n1 wdO wpOB wpOO wQyzx wQxzy wQ wdT i j)
    (hWdO : W.getD wdO [] = powN (uvt sc 1 1 4).su k)
    (hWpOB : W.getD wpOB [] = (uvtPOB sc).q k)
    (hWpOO : W.getD wpOO [] = (uvtPOO sc).q k)
    (hWQyzx : W.getD wQyzx [] = (uvtQyzx sc).q k)
    (hWQxzy : W.getD wQxzy [] = (uvtQxzy sc).q k)
    (hWQ : W.getD wQ [] = (uvt sc 2 2 2).q k)
    (hWdT : W.getD wdT [] = powN (uvtT2 sc).su k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < nP + 2 * n1) :
    rval (rowAt rows i j) (fun r => ext (yv3 sc nt c) (cols.getD r 0)) = GpivO sc c k nP n1 i j := by
  rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
        W cols rows _ _ hok hij hj]
  simp only [BSpec.parts, hP j hj i hij]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  have dO : ∀ m0 : Fin 8, ev3 (powN (uvt sc 1 1 4).su k) (nx sc 1 (dot3 c.y (c.o m0))) 0 0 =
      (1 - dot3 c.y (c.o m0) ^ 2) ^ k :=
    fun m0 => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_val' sc 1 1 4 (h.pos 1 (by norm_num)).1 _) k
  have pOB : ∀ (a : Fin 3) (m0 : Fin 8), ev3 ((uvtPOB sc).q k) (nx sc 0 (dot3 c.y (c.b a)))
      (nx sc 1 (dot3 c.y (c.o m0))) (nx sc 3 (dot3 (c.b a) (c.o m0))) =
      (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.b a)) (dot3 c.y (c.b a)) k).1 := by
    intro a m0
    have hu : ev3 (uvtPOB sc).u (nx sc 0 (dot3 c.y (c.b a))) (nx sc 1 (dot3 c.y (c.o m0)))
        (nx sc 3 (dot3 (c.b a) (c.o m0))) = dot3 (c.o m0) c.y := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) c.y]; exact ev3_crd3 sc 1 1 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtPOB sc).v (nx sc 0 (dot3 c.y (c.b a))) (nx sc 1 (dot3 c.y (c.o m0)))
        (nx sc 3 (dot3 (c.b a) (c.o m0))) = dot3 (c.o m0) (c.b a) := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) (c.b a)]; exact ev3_crd3 sc 3 2 (h.pos 3 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtPOB sc).t (nx sc 0 (dot3 c.y (c.b a))) (nx sc 1 (dot3 c.y (c.o m0)))
        (nx sc 3 (dot3 (c.b a) (c.o m0))) = dot3 c.y (c.b a) :=
      ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtPOB sc) _ _ _ _ _ _ hu hv ht k).1
  have pOO : ∀ m0 m : Fin 8, ev3 ((uvtPOO sc).q k) (nx sc 1 (dot3 c.y (c.o m0)))
      (nx sc 1 (dot3 c.y (c.o m))) (nx sc 4 (dot3 (c.o m0) (c.o m))) =
      (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.o m)) (dot3 c.y (c.o m)) k).1 := by
    intro m0 m
    have hu : ev3 (uvtPOO sc).u (nx sc 1 (dot3 c.y (c.o m0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 4 (dot3 (c.o m0) (c.o m))) = dot3 (c.o m0) c.y := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) c.y]; exact ev3_crd3 sc 1 0 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtPOO sc).v (nx sc 1 (dot3 c.y (c.o m0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 4 (dot3 (c.o m0) (c.o m))) = dot3 (c.o m0) (c.o m) :=
      ev3_crd3 sc 4 2 (h.pos 4 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtPOO sc).t (nx sc 1 (dot3 c.y (c.o m0))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 4 (dot3 (c.o m0) (c.o m))) = dot3 c.y (c.o m) :=
      ev3_crd3 sc 1 1 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtPOO sc) _ _ _ _ _ _ hu hv ht k).1
  have qYZX : ∀ (a1 a2 : Fin 3) (m0 : Fin 8),
      ev3 ((uvtQyzx sc).q k) (nx sc 2 (dot3 (c.b a1) (c.b a2)))
        (nx sc 2 (dot3 (c.b a1) (c.o m0))) (nx sc 2 (dot3 (c.b a2) (c.o m0))) =
      (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 := by
    intro a1 a2 m0
    have hu : ev3 (uvtQyzx sc).u (nx sc 2 (dot3 (c.b a1) (c.b a2)))
        (nx sc 2 (dot3 (c.b a1) (c.o m0))) (nx sc 2 (dot3 (c.b a2) (c.o m0))) = dot3 (c.o m0) (c.b a1) := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) (c.b a1)]; exact ev3_crd3 sc 2 1 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtQyzx sc).v (nx sc 2 (dot3 (c.b a1) (c.b a2)))
        (nx sc 2 (dot3 (c.b a1) (c.o m0))) (nx sc 2 (dot3 (c.b a2) (c.o m0))) = dot3 (c.o m0) (c.b a2) := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) (c.b a2)]; exact ev3_crd3 sc 2 2 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtQyzx sc).t (nx sc 2 (dot3 (c.b a1) (c.b a2)))
        (nx sc 2 (dot3 (c.b a1) (c.o m0))) (nx sc 2 (dot3 (c.b a2) (c.o m0))) = dot3 (c.b a1) (c.b a2) :=
      ev3_crd3 sc 2 0 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtQyzx sc) _ _ _ _ _ _ hu hv ht k).1
  have qXZY : ∀ (a : Fin 3) (m0 m1 : Fin 8),
      ev3 ((uvtQxzy sc).q k) (nx sc 2 (dot3 (c.b a) (c.o m0)))
        (nx sc 2 (dot3 (c.b a) (c.o m1))) (nx sc 2 (dot3 (c.o m0) (c.o m1))) =
      (qreal (dot3 (c.o m0) (c.b a)) (dot3 (c.o m0) (c.o m1)) (dot3 (c.b a) (c.o m1)) k).1 := by
    intro a m0 m1
    have hu : ev3 (uvtQxzy sc).u (nx sc 2 (dot3 (c.b a) (c.o m0)))
        (nx sc 2 (dot3 (c.b a) (c.o m1))) (nx sc 2 (dot3 (c.o m0) (c.o m1))) = dot3 (c.o m0) (c.b a) := by
      rw [Thomson.StarInst7.dot3_comm (c.o m0) (c.b a)]; exact ev3_crd3 sc 2 0 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    have hv : ev3 (uvtQxzy sc).v (nx sc 2 (dot3 (c.b a) (c.o m0)))
        (nx sc 2 (dot3 (c.b a) (c.o m1))) (nx sc 2 (dot3 (c.o m0) (c.o m1))) = dot3 (c.o m0) (c.o m1) :=
      ev3_crd3 sc 2 2 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    have ht : ev3 (uvtQxzy sc).t (nx sc 2 (dot3 (c.b a) (c.o m0)))
        (nx sc 2 (dot3 (c.b a) (c.o m1))) (nx sc 2 (dot3 (c.o m0) (c.o m1))) = dot3 (c.b a) (c.o m1) :=
      ev3_crd3 sc 2 1 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)
    exact (ev3_qpair (uvtQxzy sc) _ _ _ _ _ _ hu hv ht k).1
  have qTr : ∀ u v w : V3, ev3 ((uvt sc 2 2 2).q k) (nx sc 2 (dot3 u v)) (nx sc 2 (dot3 u w)) (nx sc 2 (dot3 v w)) =
      (qreal (dot3 u v) (dot3 u w) (dot3 v w) k).1 := by
    intro u v w
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
      (dot3 u v) (dot3 u w) (dot3 v w)
    exact (ev3_qpair (uvt sc 2 2 2) _ _ _ _ _ _ hu hv ht k).1
  have dT : ∀ x y t : ℝ, ev3 (powN (uvtT2 sc).su k) x y (nx sc 2 t) = (1 - t ^ 2) ^ k :=
    fun x y t => Thomson.Cap55.ev3_powN' _ _ _ _ _ (su_t2_val sc h x y t) k
  unfold GpivO
  have h12 : ∀ m0 : Fin 8,
      (∑ s1 : Fin 12, ∑ s2 : Fin 12, alphaPivO sc c m0 nP n1 i s1 * alphaPivO sc c m0 nP n1 j s2 *
        (qreal (dot3 (c.o m0) (ptsB c s1)) (dot3 (c.o m0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) =
      (let ay := fun r => if r < nP then cheb r (nx sc 1 (dot3 c.y (c.o m0))) else 0
       let ab := fun r (a : Fin 3) => if nP ≤ r ∧ r < nP + n1 then cheb (r - nP) (nx sc 2 (dot3 (c.b a) (c.o m0))) / 3 else 0
       let ao := fun r (m : Fin 8) => if m ≠ m0 then (if nP + n1 ≤ r then cheb (r - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m))) / 7 else 0) else 0
       ay i * ay j * (1 - dot3 c.y (c.o m0) ^ 2) ^ k +
       (∑ a : Fin 3, ay i * ab j a * (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.b a)) (dot3 c.y (c.b a)) k).1) +
       (∑ m : Fin 8, ay i * ao j m * (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.o m)) (dot3 c.y (c.o m)) k).1) +
       (∑ a : Fin 3, ab i a * ay j * (qreal (dot3 (c.o m0) (c.b a)) (dot3 (c.o m0) c.y) (dot3 (c.b a) c.y) k).1) +
       (∑ m : Fin 8, ao i m * ay j * (qreal (dot3 (c.o m0) (c.o m)) (dot3 (c.o m0) c.y) (dot3 (c.o m) c.y) k).1) +
       (∑ a1 : Fin 3, ∑ a2 : Fin 3, ab i a1 * ab j a2 * (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1) +
       (∑ a1 : Fin 3, ∑ m2 : Fin 8, ab i a1 * ao j m2 * (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1) +
       (∑ m1 : Fin 8, ∑ a2 : Fin 3, ao i m1 * ab j a2 * (qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.o m1) (c.b a2)) k).1) +
       (∑ m1 : Fin 8, ∑ m2 : Fin 8, ao i m1 * ao j m2 * (qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1)) := by
    intro m0
    rw [Thomson.Cap7.dsum_cons (n := 11)]
    simp only [ptsB, Fin.cons_zero, Fin.cons_succ]
    rw [show alphaPivO sc c m0 nP n1 i 0 = (if i < nP then cheb i (nx sc 1 (dot3 c.y (c.o m0))) else 0) from rfl,
        show alphaPivO sc c m0 nP n1 j 0 = (if j < nP then cheb j (nx sc 1 (dot3 c.y (c.o m0))) else 0) from rfl]
    rw [sum11_38, sum11_38, sum11_38,
        Finset.sum_congr rfl (fun a _ => sum11_38 _),
        Finset.sum_congr rfl (fun m _ => sum11_38 _)]
    simp only [alphaPivO_b, alphaPivO_o, pts3_b, pts3_o, hy.unitY,
      Thomson.StarInst7.dot3_comm (c.o m0) c.y,
      (Thomson.StarInst7.qreal_diag (dot3 c.y (c.o m0)) k).1,
      Finset.sum_add_distrib]
    ring
  simp_rw [h12]
  by_cases hjP : j < nP
  · -- Case 1: P x P
    have hiP : i < nP := lt_of_le_of_lt hij hjP
    simp only [pivOParts, if_pos hjP, if_pos hiP,
      show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
      show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
      if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
      Sx3, Ox3, Cx3, if_pos (show (1 : ℕ) < 10 by norm_num), if_pos (show (1 : ℕ) < 5 by norm_num), avg_map,
      show c.samp 1 = c.sO from rfl, crdG3, if_pos (show (1 : ℕ) < 2 by norm_num), hWdO, Cfg3.avg_sO,
      m3, cheb_zero, one_mul, mul_one, dO]
    push_cast; rw [one_mul]
    rw [Finset.sum_div, Finset.sum_div]; apply Finset.sum_congr rfl; intro m0 _; ring
  · by_cases hjB : j < nP + n1
    · have hjB' : nP ≤ j ∧ j < nP + n1 := ⟨by omega, hjB⟩
      by_cases hiP : i < nP
      · -- Case 2: P x B
        simp only [pivOParts, if_neg hjP, if_pos hjB, if_pos hiP, if_pos hjB',
          show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
          if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num), avg_map,
          show c.samp 3 = c.sBO from rfl, crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
          show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl, hWpOB, Cfg3.avg_sBO,
          m3, cheb_zero, one_mul, mul_one]
        simp_rw [pOB, nx3]
        push_cast; rw [one_mul, Finset.sum_comm]
        have e : ∀ m0 : Fin 8,
            (∑ a : Fin 3, cheb i (nx sc 1 (dot3 c.y (c.o m0))) *
              (cheb (j - nP) (nx sc 2 (dot3 (c.b a) (c.o m0))) / 3) *
              (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.b a)) (dot3 c.y (c.b a)) k).1) =
            (∑ a : Fin 3, (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.b a)) (dot3 c.y (c.b a)) k).1 *
              cheb i (nx sc 1 (dot3 c.y (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a) (c.o m0)))) / 3 := by
          intro m0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _; ring
        simp_rw [e, ← Finset.sum_div]; ring
      · -- Case 3: B x B
        have hiB' : nP ≤ i ∧ i < nP + n1 := ⟨by omega, lt_of_le_of_lt hij hjB⟩
        simp only [pivOParts, if_neg hjP, if_pos hjB, if_neg hiP, if_pos hiB', if_pos hjB',
          show ¬ (nP + n1 ≤ i) by omega, show ¬ (nP + n1 ≤ j) by omega,
          if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_neg (show ¬ (11 : ℕ) < 10 by norm_num), if_neg (show ¬ (11 : ℕ) < 5 by norm_num),
          if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num), avg_map,
          show c.tsamp 1 = c.sBBO from rfl, show c.samp 3 = c.sBO from rfl,
          crdTr, crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
          show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
          hWQyzx, hWdT, Cfg3.avg_sBBO, Cfg3.avg_sBO, m3, cheb_zero, one_mul, mul_one, qYZX, nx3, dT]
        have esplit : ∀ m0 : Fin 8,
            (∑ a1 : Fin 3, ∑ a2 : Fin 3,
              (cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) / 3) *
              (cheb (j - nP) (nx sc 2 (dot3 (c.b a2) (c.o m0))) / 3) *
              (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1) =
            (∑ a1 : Fin 3, ∑ a2 : Fin 3, if a2 ≠ a1 then
              (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a2) (c.o m0))) else 0) / 9 +
            (∑ a1 : Fin 3, (1 - dot3 (c.b a1) (c.o m0) ^ 2) ^ k *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0)))) / 9 := by
          intro m0
          rw [dsum_split]
          congr 1
          · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a2 _; split_ifs <;> ring
          · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            rw [hy.unitB a1, (Thomson.StarInst7.qreal_diag _ k).1, Thomson.StarInst7.dot3_comm (c.o m0) (c.b a1)]; ring
        simp_rw [esplit, Finset.sum_add_distrib, ← Finset.sum_div]
        have hswap1 : ∑ m0 : Fin 8, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
            (if a2 ≠ a1 then (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a2) (c.o m0))) else 0) =
            ∑ a1 : Fin 3, ∑ a2 : Fin 3,
              (if a2 ≠ a1 then ∑ m0 : Fin 8,
                (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.b a2)) (dot3 (c.b a1) (c.b a2)) k).1 *
                cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
                cheb (j - nP) (nx sc 2 (dot3 (c.b a2) (c.o m0))) else 0) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a1 _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a2 _
          by_cases ha : a2 ≠ a1 <;> simp [ha]
        have hswap2 : ∑ m0 : Fin 8, ∑ a1 : Fin 3,
            (1 - dot3 (c.b a1) (c.o m0) ^ 2) ^ k *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) =
            ∑ a1 : Fin 3, ∑ m0 : Fin 8,
              (1 - dot3 (c.b a1) (c.o m0) ^ 2) ^ k *
              cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
              cheb (j - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) := Finset.sum_comm
        rw [hswap1, hswap2]; push_cast; ring
    · have hjO : nP + n1 ≤ j := by omega
      by_cases hiP : i < nP
      · -- Case 4: P x O
        simp only [pivOParts, if_neg hjP, if_neg hjB, if_pos hiP, if_pos hjO,
          show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
          show ¬ (nP + n1 ≤ i) by omega,
          if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
          Sx3, Ox3, Cx3, if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num), avg_map,
          show c.samp 4 = c.sOO from rfl, crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
          show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl, hWpOO, Cfg3.avg_sOO,
          m3, cheb_zero, one_mul, mul_one]
        simp_rw [pOO, nx4]
        push_cast; rw [one_mul]
        have e : ∀ m0 : Fin 8,
            (∑ m : Fin 8, cheb i (nx sc 1 (dot3 c.y (c.o m0))) *
              (if m ≠ m0 then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m))) / 7 else 0) *
              (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.o m)) (dot3 c.y (c.o m)) k).1) =
            (∑ m : Fin 8, if m ≠ m0 then
              (qreal (dot3 (c.o m0) c.y) (dot3 (c.o m0) (c.o m)) (dot3 c.y (c.o m)) k).1 *
              cheb i (nx sc 1 (dot3 c.y (c.o m0))) *
              cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m))) else 0) / 7 := by
          intro m0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
        simp_rw [e, ← Finset.sum_div]; ring
      · by_cases hiB : i < nP + n1
        · -- Case 5: B x O
          have hiB' : nP ≤ i ∧ i < nP + n1 := ⟨by omega, hiB⟩
          simp only [pivOParts, if_neg hjP, if_neg hjB, if_neg hiP, if_pos hiB, if_pos hiB', if_pos hjO,
            show ¬ (nP ≤ j ∧ j < nP + n1) by omega, show ¬ (nP + n1 ≤ i) by omega,
            if_false, ite_self, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
            Sx3, Ox3, Cx3, if_neg (show ¬ (12 : ℕ) < 10 by norm_num), if_neg (show ¬ (12 : ℕ) < 5 by norm_num),
            show c.tsamp 2 = c.sBOO from rfl, crdTr, hWQxzy, Cfg3.avg_sBOO, m3, cheb_zero, one_mul, mul_one, qXZY]
          push_cast; rw [one_mul]
          have e : ∀ m0 : Fin 8,
              (∑ a1 : Fin 3, ∑ m2 : Fin 8,
                (cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) / 3) *
                (if m2 ≠ m0 then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2))) / 7 else 0) *
                (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1) =
              (∑ a1 : Fin 3, ∑ m2 : Fin 8, if m2 ≠ m0 then
                (qreal (dot3 (c.o m0) (c.b a1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.b a1) (c.o m2)) k).1 *
                cheb (i - nP) (nx sc 2 (dot3 (c.b a1) (c.o m0))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2))) else 0) / 21 := by
            intro m0; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a1 _
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m2 _; split_ifs <;> ring
          simp_rw [e, ← Finset.sum_div]
          rw [Finset.sum_comm]; ring
        · -- Case 6: O x O
          have hiO : nP + n1 ≤ i := by omega
          simp only [pivOParts, if_neg hjP, if_neg hjB, if_neg hiP, if_neg hiB, if_pos hiO, if_pos hjO,
            show ¬ (nP ≤ i ∧ i < nP + n1) by omega, show ¬ (nP ≤ j ∧ j < nP + n1) by omega,
            if_false, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partVal,
            Sx3, Ox3, Cx3, if_neg (show ¬ (13 : ℕ) < 10 by norm_num), if_neg (show ¬ (13 : ℕ) < 5 by norm_num),
            if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num), avg_map,
            show c.tsamp 3 = c.sOOO from rfl, show c.samp 4 = c.sOO from rfl,
            crdTr, crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
            show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
            hWQ, hWdT, Cfg3.avg_sOOO, Cfg3.avg_sOO, m3, cheb_zero, one_mul, mul_one, qTr, nx4, dT]
          have esplit : ∀ m0 : Fin 8,
              (∑ m1 : Fin 8, ∑ m2 : Fin 8,
                (if m1 ≠ m0 then cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) / 7 else 0) *
                (if m2 ≠ m0 then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2))) / 7 else 0) *
                (qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1) =
              (∑ m1 : Fin 8, ∑ m2 : Fin 8, if m1 ≠ m0 ∧ m2 ≠ m0 ∧ m2 ≠ m1 then
                (qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1 *
                cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2))) else 0) / 49 +
              (∑ m1 : Fin 8, if m1 ≠ m0 then
                (1 - dot3 (c.o m0) (c.o m1) ^ 2) ^ k *
                cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) *
                cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) else 0) / 49 := by
            intro m0
            have h1 : ∀ m1 m2 : Fin 8,
                (if m1 ≠ m0 then cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) / 7 else 0) *
                (if m2 ≠ m0 then cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2))) / 7 else 0) *
                (qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1 =
                if m1 ≠ m0 ∧ m2 ≠ m0 then
                  ((qreal (dot3 (c.o m0) (c.o m1)) (dot3 (c.o m0) (c.o m2)) (dot3 (c.o m1) (c.o m2)) k).1 *
                    cheb (i - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m1))) *
                    cheb (j - (nP + n1)) (nx sc 2 (dot3 (c.o m0) (c.o m2)))) / 49 else 0 := by
              intro m1 m2; by_cases h1 : m1 ≠ m0 <;> by_cases h2 : m2 ≠ m0 <;> simp [h1, h2] <;> ring
            simp_rw [h1]
            rw [dsum_ne_split m0]
            congr 1
            · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m1 _
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m2 _; split_ifs <;> ring
            · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro m1 _
              rw [hy.unitO m1, (Thomson.StarInst7.qreal_diag _ k).1]; split_ifs <;> ring
          simp_rw [esplit, Finset.sum_add_distrib, ← Finset.sum_div]; push_cast; ring

theorem pivO_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (nP n1 k wdO wpOB wpOO wQyzx wQxzy wQ wdT : ℕ) (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows (nP + 2 * n1) (.gen P) = true)
    (hP : ∀ j < nP + 2 * n1, ∀ i ≤ j, (P.getD j []).getD i [] = pivOParts nP n1 wdO wpOB wpOO wQyzx wQxzy wQ wdT i j)
    (hWdO : W.getD wdO [] = powN (uvt sc 1 1 4).su k)
    (hWpOB : W.getD wpOB [] = (uvtPOB sc).q k)
    (hWpOO : W.getD wpOO [] = (uvtPOO sc).q k)
    (hWQyzx : W.getD wQyzx [] = (uvtQyzx sc).q k)
    (hWQxzy : W.getD wQxzy [] = (uvtQxzy sc).q k)
    (hWQ : W.getD wQ [] = (uvt sc 2 2 2).q k)
    (hWdT : W.getD wdT [] = powN (uvtT2 sc).su k) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) (nP + 2 * n1) := by
  intro v
  have hM : ∀ a ∈ range (nP + 2 * n1), ∀ b ∈ range (nP + 2 * n1),
      matOf rows cols (ext (yv3 sc nt c)) a b = GpivO sc c k nP n1 a b := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    unfold matOf; split_ifs with hab
    · exact pivO_entry sc h nt c hy W cols rows nP n1 k wdO wpOB wpOO wQyzx wQxzy wQ wdT P hok hP
        hWdO hWpOB hWpOO hWQyzx hWQxzy hWQ hWdT hab hb'
    · rw [pivO_entry sc h nt c hy W cols rows nP n1 k wdO wpOB wpOO wQyzx wQxzy wQ wdT P hok hP
        hWdO hWpOB hWpOO hWQyzx hWQxzy hWQ hWdT (by omega) ha', GpivO_symm]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => by rw [hM a ha b hb]))]
  have hptsB : ∀ idx : Fin 12, dot3 (ptsB c idx) (ptsB c idx) = 1 := by
    intro idx; refine Fin.cases ?_ (fun j => ?_) idx
    · simpa [ptsB] using hy.unitY
    · simpa [ptsB] using unit_pts3 c hy j
  have hswap : ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1),
      v a * GpivO sc c k nP n1 a b * v b =
      (∑ m0 : Fin 8, ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1),
        v a * (∑ s1 : Fin 12, ∑ s2 : Fin 12,
          alphaPivO sc c m0 nP n1 a s1 * alphaPivO sc c m0 nP n1 b s2 *
          (qreal (dot3 (c.o m0) (ptsB c s1)) (dot3 (c.o m0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) *
        v b) / 8 := by
    unfold GpivO
    rw [Finset.sum_div]
    calc _ = ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1), ∑ m0 : Fin 8,
          (v a * (∑ s1 : Fin 12, ∑ s2 : Fin 12,
            alphaPivO sc c m0 nP n1 a s1 * alphaPivO sc c m0 nP n1 b s2 *
            (qreal (dot3 (c.o m0) (ptsB c s1)) (dot3 (c.o m0) (ptsB c s2)) (dot3 (ptsB c s1) (ptsB c s2)) k).1) *
          v b) / 8 := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro m0 _; ring
      _ = ∑ a ∈ range (nP + 2 * n1), ∑ m0 : Fin 8, ∑ b ∈ range (nP + 2 * n1), _ := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ m0 : Fin 8, ∑ a ∈ range (nP + 2 * n1), ∑ b ∈ range (nP + 2 * n1), _ := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro m0 _; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_div]
  rw [hswap]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro m0 _
  exact gram_psd (c.o m0) (hy.unitO m0) (ptsB c) hptsB k (nP + 2 * n1) (fun a => alphaPivO sc c m0 nP n1 a) v

end Thomson.Cap3
