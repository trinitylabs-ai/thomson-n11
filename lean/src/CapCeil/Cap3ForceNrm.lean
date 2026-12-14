import CapCeil.Cap3Force

/-! # Normalized (`nrm3`) Certificate Row Soundness Wrappers (`pure_kernel`) -/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Recip Finset
set_option maxHeartbeats 800000

/-- `polar_by_group` row for `group = B`, test degree `deg`, sign `σ ∈ {1, -1}`. -/
theorem forceB_nrm (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (ch : List ℚ) (n deg wo wfBB wfBO : ℕ) (err σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS ch n (nx sc 2 t)| ≤ err)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (2 / 10), 2, (deg, 0, 0), (0, 0, 0), wfBB⟩,
       ⟨σ * (8 / 10), 3, (deg, 0, 0), (0, 0, 0), wfBO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (2 / 10), 2, (deg, 0, 0), (0, 0, 0), wfBB⟩,
       ⟨σ * (8 / 10), 3, (deg, 0, 0), (0, 0, 0), wfBO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWfBB : W.getD wfBB [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch n)))
    (hWfBO : W.getD wfBO [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch n))) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 2 = c.sBB from rfl, show c.samp 3 = c.sBO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (3 : ℕ) < 2 by norm_num), show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    hWo, hWfBB, hWfBO, ev3_nrm3, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have herr0 : (0 : ℝ) ≤ err := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hBB : ∀ q ∈ c.sBB,
      |cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq
    have hc1 := cheb_abs_le _ (hy.hB a) deg
    have hp1 := proj_abs_le_one c.y (c.b a) (c.b a') hy.unitY (hy.unitB a) (hy.unitB a')
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB a a' hne)
    have hf1 := hfit (dot3 (c.b a) (c.b a')) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 0 (dot3 c.y (c.b a)))| * |dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hBO : ∀ q ∈ c.sBO,
      |cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨a, -, m, -, rfl⟩ := hq
    have hc1 := cheb_abs_le _ (hy.hB a) deg
    have hp1 := proj_abs_le_one c.y (c.b a) (c.o m) hy.unitY (hy.unitB a) (hy.unitO m)
    have hbo_nx : |nx sc 2 (dot3 (c.b a) (c.o m))| ≤ 1 := by rw [← nx3]; exact hy.hBO a m
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hbo_nx
    have hf1 := hfit (dot3 (c.b a) (c.o m)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 0 (dot3 c.y (c.b a)))| * |dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hevBB : avg c.sBB (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2)) *
        cheb deg (nx sc 0 (dot3 c.y q.1))) =
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht]
    push_cast; ring
  have hevBO : avg c.sBO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2)) *
        cheb deg (nx sc 0 (dot3 c.y q.1))) =
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx3]
    push_cast; ring
  rw [hevBB, hevBO]
  have hz := groupB_tang_zero c hy hst (fun u => cheb deg (nx sc 0 u))
  have hbBB := abs_avg_le_const c.sBB (c.samp_ne_nil 2) _ err hBB
  have hbBO := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ err hBO
  have hdiffBB : avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  have hdiffBO : avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiffBB] at hbBB; rw [hdiffBO] at hbBO
  obtain ⟨hbBB1, hbBB2⟩ := abs_le.mp hbBB
  obtain ⟨hbBO1, hbBO2⟩ := abs_le.mp hbBO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

/-- `polar_by_group` row for `group = O`, test degree `deg`, sign `σ ∈ {1, -1}`. -/
theorem forceO_nrm (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (ch : List ℚ) (n deg wo wfOB wfOO : ℕ) (err σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS ch n (nx sc 2 t)| ≤ err)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 10), 3, (0, deg, 0), (0, 0, 0), wfOB⟩,
       ⟨σ * (7 / 10), 4, (deg, 0, 0), (0, 0, 0), wfOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 10), 3, (0, deg, 0), (0, 0, 0), wfOB⟩,
       ⟨σ * (7 / 10), 4, (deg, 0, 0), (0, 0, 0), wfOO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWfOB : W.getD wfOB [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch n)))
    (hWfOO : W.getD wfOO [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch n))) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (4 : ℕ) < 2 by norm_num), show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWo, hWfOB, hWfOO, ev3_nrm3, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  have herr0 : (0 : ℝ) ≤ err := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hOB : ∀ q ∈ c.sBO,
      |cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨a, -, m, -, rfl⟩ := hq
    have hc1 := cheb_abs_le _ (hy.hO m) deg
    have hp1 := proj_abs_le_one c.y (c.o m) (c.b a) hy.unitY (hy.unitO m) (hy.unitB a)
    rw [Thomson.StarInst7.dot3_comm (c.o m) (c.b a)] at hp1
    have hbo_nx : |nx sc 2 (dot3 (c.b a) (c.o m))| ≤ 1 := by rw [← nx3]; exact hy.hBO a m
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hbo_nx
    have hf1 := hfit (dot3 (c.b a) (c.o m)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 1 (dot3 c.y (c.o m)))| * |dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hOO : ∀ q ∈ c.sOO,
      |cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sOO, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hne := mem_pairsNe hp
    have hc1 := cheb_abs_le _ (hy.hO p.1) deg
    have hp1 := proj_abs_le_one c.y (c.o p.1) (c.o p.2) hy.unitY (hy.unitO p.1) (hy.unitO p.2)
    have hoo_nx : |nx sc 2 (dot3 (c.o p.1) (c.o p.2))| ≤ 1 := by rw [← nx4]; exact hy.hOO p.1 p.2 hne
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hoo_nx
    have hf1 := hfit (dot3 (c.o p.1) (c.o p.2)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 1 (dot3 c.y (c.o p.1)))| * |dot3 c.y (c.o p.2) - dot3 c.y (c.o p.1) * dot3 (c.o p.1) (c.o p.2)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hevOB : avg c.sBO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2)) *
        cheb deg (nx sc 1 (dot3 c.y q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx3]
    push_cast; ring
  have hevOO : avg c.sOO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch n))
        (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2)) *
        cheb deg (nx sc 1 (dot3 c.y q.1))) =
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx4]
    push_cast; ring
  rw [hevOB, hevOO]
  have hz := groupO_tang_zero c hy hst (fun v => cheb deg (nx sc 1 v))
  have hbOB := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ err hOB
  have hbOO := abs_avg_le_const c.sOO (c.samp_ne_nil 4) _ err hOO
  have hdiffOB : avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  have hdiffOO : avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiffOB] at hbOB; rw [hdiffOO] at hbOO
  obtain ⟨hbOB1, hbOB2⟩ := abs_le.mp hbOB
  obtain ⟨hbOO1, hbOO2⟩ := abs_le.mp hbOO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

/-- `strong_minimizer_force` `balance` row (`σ ∈ {1, -1}`, rows 0 and 1). -/
theorem balance_nrm (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (cf : List ℚ) (n wo wbBB wbBO wbOO : ℕ) (ef σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr t - gS cf n (nx sc 2 t)| ≤ ef)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨ef, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 110), 2, (0, 0, 0), (0, 0, 0), wbBB⟩,
       ⟨σ * (24 / 110), 3, (0, 0, 0), (0, 0, 0), wbBO⟩,
       ⟨σ * (28 / 110), 4, (0, 0, 0), (0, 0, 0), wbOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨ef, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 110), 2, (0, 0, 0), (0, 0, 0), wbBB⟩,
       ⟨σ * (24 / 110), 3, (0, 0, 0), (0, 0, 0), wbBO⟩,
       ⟨σ * (28 / 110), 4, (0, 0, 0), (0, 0, 0), wbOO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWbBB : W.getD wbBB [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 cf n)))
    (hWbBO : W.getD wbBO [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 cf n)))
    (hWbOO : W.getD wbOO [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 cf n))) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 2 = c.sBB from rfl,
    show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (3 : ℕ) < 2 by norm_num), if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
    show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWo, hWbBB, hWbBO, hWbOO, ev3_nrm3, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  have hef0 : (0 : ℝ) ≤ ef := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hpt : ∀ (a b : V3), dot3 a a = 1 → dot3 b b = 1 → |nx sc 2 (dot3 a b)| ≤ 1 →
      |(dot3 c.y a + dot3 c.y b) * (gS cf n (nx sc 2 (dot3 a b)) - Fr (dot3 a b))| ≤ 2 * (ef : ℝ) := by
    intro a b ha hb hnx
    have hu := unit_dot_abs_le_one c.y a hy.unitY ha
    have hv := unit_dot_abs_le_one c.y b hy.unitY hb
    have huv : |dot3 c.y a + dot3 c.y b| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hnx
    have hf1 := hfit (dot3 a b) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul]
    exact mul_le_mul huv hf1 (abs_nonneg _) (by norm_num)
  have hBB : ∀ q ∈ c.sBB, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq
    exact hpt _ _ (hy.unitB a) (hy.unitB a') (hy.hBB a a' hne)
  have hBO : ∀ q ∈ c.sBO, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq; obtain ⟨a, -, m, -, rfl⟩ := hq
    exact hpt _ _ (hy.unitB a) (hy.unitO m) (by rw [← nx3]; exact hy.hBO a m)
  have hOO : ∀ q ∈ c.sOO, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; simp only [Cfg3.sOO, List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    exact hpt _ _ (hy.unitO p.1) (hy.unitO p.2) (by rw [← nx4]; exact hy.hOO p.1 p.2 (mem_pairsNe hp))
  have hevBB : avg c.sBB (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 cf n))
      (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2))) =
      avg c.sBB (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv]; push_cast; ring
  have hevBO : avg c.sBO (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 cf n))
      (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, nx3]; push_cast; ring
  have hevOO : avg c.sOO (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 cf n))
      (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2))) =
      avg c.sOO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, nx4]; push_cast; ring
  rw [hevBB, hevBO, hevOO]
  have hz := balance_tang_zero c hy hst
  have hbBB := abs_avg_le_const c.sBB (c.samp_ne_nil 2) _ (2 * (ef : ℝ)) hBB
  have hbBO := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ (2 * (ef : ℝ)) hBO
  have hbOO := abs_avg_le_const c.sOO (c.samp_ne_nil 4) _ (2 * (ef : ℝ)) hOO
  have hdiff : ∀ (S : List (V3 × V3)),
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))) =
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) -
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * Fr (dot3 q.1 q.2)) := by
    intro S; rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiff] at hbBB hbBO hbOO
  obtain ⟨_, _⟩ := abs_le.mp hbBB
  obtain ⟨_, _⟩ := abs_le.mp hbBO
  obtain ⟨_, _⟩ := abs_le.mp hbOO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

private def dirPoly_unused (sc : Scheme) (ga gb gt n : ℕ) (g ff : List ℚ) (dg df σ : ℚ) : CS3 :=
  let U := uvt sc ga gb gt
  let w := lin3 [(1, U.u), (-1, U.v)]
  let w2 := mul3 w w
  let uv2 := lin3 [(1 / 2, mul3 U.u U.u), (1 / 2, mul3 U.v U.v)]
  lin3 [(dg, w2), (df, uv2), (σ, mul3 w2 (tou3 g n)), (-σ, mul3 uv2 (tou3 ff n))]

/-- `strong_minimizer_force` `dirichlet` row (`σ ∈ {1, -1}`, rows 2 and 3). -/
theorem dirichlet_nrm (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (g ff : List ℚ) (n wdBB wdBO wdOO : ℕ) (dg df σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit3 : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS g n (nx sc 2 t)| ≤ dg)
    (hfit1 : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr t - gS ff n (nx sc 2 t)| ≤ df)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨3 / 55, 2, (0, 0, 0), (0, 0, 0), wdBB⟩,
       ⟨24 / 55, 3, (0, 0, 0), (0, 0, 0), wdBO⟩,
       ⟨28 / 55, 4, (0, 0, 0), (0, 0, 0), wdOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨3 / 55, 2, (0, 0, 0), (0, 0, 0), wdBB⟩,
       ⟨24 / 55, 3, (0, 0, 0), (0, 0, 0), wdBO⟩,
       ⟨28 / 55, 4, (0, 0, 0), (0, 0, 0), wdOO⟩] = true)
    (hWdBB : W.getD wdBB [] = nrm3 (dirPoly sc 0 0 2 n g ff dg df σ))
    (hWdBO : W.getD wdBO [] = nrm3 (dirPoly sc 0 1 3 n g ff dg df σ))
    (hWdOO : W.getD wdOO [] = nrm3 (dirPoly sc 1 1 4 n g ff dg df σ)) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 2 = c.sBB from rfl, show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
    show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWdBB, hWdBO, hWdOO, ev3_nrm3, m3, cheb_zero, one_mul, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  let E := fun q : V3 × V3 =>
    (dg : ℝ) * (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 +
    (df : ℝ) * ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) +
    (σ : ℝ) * ((dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * (gS g n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2)) -
      ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * (gS ff n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2)))
  let D := fun q : V3 × V3 =>
    (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * Fr3 (dot3 q.1 q.2) -
    ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * Fr (dot3 q.1 q.2)
  have hpt : ∀ (q : V3 × V3), |nx sc 2 (dot3 q.1 q.2)| ≤ 1 → 0 ≤ E q := by
    intro q hnx
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hnx
    obtain ⟨hg1, hg2⟩ := abs_le.mp (hfit3 (dot3 q.1 q.2) ht1 ht2)
    obtain ⟨hf1, hf2⟩ := abs_le.mp (hfit1 (dot3 q.1 q.2) ht1 ht2)
    set w2 : ℝ := (dot3 c.y q.1 - dot3 c.y q.2) ^ 2
    set uv2 : ℝ := (dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2
    have hw2 : 0 ≤ w2 := sq_nonneg _
    have huv2 : 0 ≤ uv2 := by dsimp only [uv2]; positivity
    have mw1 := mul_le_mul_of_nonneg_left hg1 hw2
    have mw2 := mul_le_mul_of_nonneg_left hg2 hw2
    have mu1 := mul_le_mul_of_nonneg_left hf1 huv2
    have mu2 := mul_le_mul_of_nonneg_left hf2 huv2
    change 0 ≤ (dg : ℝ) * w2 + (df : ℝ) * uv2 +
      (σ : ℝ) * (w2 * (gS g n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2)) -
        uv2 * (gS ff n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2)))
    rcases hσ with rfl | rfl <;> push_cast
    · linarith only [mw1, mw2, mu1, mu2]
    · linarith only [mw1, mw2, mu1, mu2]
  have hevBB : avg c.sBB (fun q => ev3 (dirPoly sc 0 0 2 n g ff dg df σ)
      (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2))) =
      avg c.sBB E + (σ : ℝ) * avg c.sBB D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv]
    push_cast; ring
  have hevBO : avg c.sBO (fun q => ev3 (dirPoly sc 0 1 3 n g ff dg df σ)
      (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2))) =
      avg c.sBO E + (σ : ℝ) * avg c.sBO D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv, nx3]
    push_cast; ring
  have hevOO : avg c.sOO (fun q => ev3 (dirPoly sc 1 1 4 n g ff dg df σ)
      (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2))) =
      avg c.sOO E + (σ : ℝ) * avg c.sOO D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv, nx4]
    push_cast; ring
  rw [hevBB, hevBO, hevOO]
  have hz : (3 / 55 : ℝ) * avg c.sBB D + (24 / 55 : ℝ) * avg c.sBO D + (28 / 55 : ℝ) * avg c.sOO D = 0 :=
    dirichlet_tang_zero c hy hst
  have hE_BB : 0 ≤ avg c.sBB E := avg_nonneg _ _ (fun q hq => by
    obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq; exact hpt _ (hy.hBB a a' hne))
  have hE_BO : 0 ≤ avg c.sBO E := avg_nonneg _ _ (fun q hq => by
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq; obtain ⟨a, -, m, -, rfl⟩ := hq
    exact hpt _ (by rw [← nx3]; exact hy.hBO a m))
  have hE_OO : 0 ≤ avg c.sOO E := avg_nonneg _ _ (fun q hq => by
    simp only [Cfg3.sOO, List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    exact hpt _ (by rw [← nx4]; exact hy.hOO p.1 p.2 (mem_pairsNe hp)))
  have hD0 : (σ : ℝ) * ((3 / 55 : ℝ) * avg c.sBB D + (24 / 55 : ℝ) * avg c.sBO D + (28 / 55 : ℝ) * avg c.sOO D) = 0 := by
    rw [hz, mul_zero]
  push_cast
  linarith only [hE_BB, hE_BO, hE_OO, hD0]

end Thomson.Cap3
