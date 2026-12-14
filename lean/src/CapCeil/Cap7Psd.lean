import CapCeil.Cap7Inst

/-! # Covering radius 53.25°–55° (w7), part 2: chord and support blocks (Claude, 2026-12-12) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem mem_sB {c : Cfg7} {q : V3 × V3} (h : q ∈ c.sB) : q = (c.y, c.b) := by
  simpa [Cfg7.sB] using h

theorem mem_sO {c : Cfg7} {q : V3 × V3} (h : q ∈ c.sO) : ∃ i, q = (c.y, c.o i) := by
  simp only [Cfg7.sO, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h; exact ⟨i, rfl⟩

theorem mem_sBO {c : Cfg7} {q : V3 × V3} (h : q ∈ c.sBO) : ∃ i, q = (c.b, c.o i) := by
  simp only [Cfg7.sBO, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h; exact ⟨i, rfl⟩

theorem mem_sOO {c : Cfg7} {q : V3 × V3} (h : q ∈ c.sOO) : ∃ i j, j ≠ i ∧ q = (c.o i, c.o j) := by
  simp only [Cfg7.sOO, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨i, _, j, ⟨_, hj⟩, rfl⟩ := h
  exact ⟨i, j, by simpa using hj, rfl⟩

/-- Geometric hypotheses in normalised coordinates. -/
structure Hyp7 (sc : Scheme) (c : Cfg7) : Prop where
  unitY : dot3 c.y c.y = 1
  unitB : dot3 c.b c.b = 1
  unitO : ∀ i, dot3 (c.o i) (c.o i) = 1
  hB : |nx sc 0 (dot3 c.y c.b)| ≤ 1
  hO : ∀ i, |nx sc 1 (dot3 c.y (c.o i))| ≤ 1
  hBO : ∀ i, |nx sc 2 (dot3 c.b (c.o i))| ≤ 1
  hOO : ∀ i j, j ≠ i → |nx sc 3 (dot3 (c.o i) (c.o j))| ≤ 1
  shB : |sh sc 0 c.y c.b| ≤ 1
  shO : ∀ i, |sh sc 1 c.y (c.o i)| ≤ 1
  shBO : ∀ i, |sh sc 2 c.b (c.o i)| ≤ 1
  shOO : ∀ i j, j ≠ i → |sh sc 3 (c.o i) (c.o j)| ≤ 1
  hout : ∀ i, dot3 c.y (c.o i) ≤ dot3 c.y c.b
  good : Good c

theorem crdG2 (sc : Scheme) (c : Cfg7) (q : V3 × V3) :
    crdG sc c 2 q = (nx sc 0 (dot3 c.y q.1), nx sc 1 (dot3 c.y q.2), nx sc 2 (dot3 q.1 q.2)) := by
  simp only [crdG]; norm_num

theorem crdG3 (sc : Scheme) (c : Cfg7) (q : V3 × V3) :
    crdG sc c 3 q = (nx sc 1 (dot3 c.y q.1), nx sc 1 (dot3 c.y q.2), nx sc 3 (dot3 q.1 q.2)) := by
  simp only [crdG]; norm_num

theorem sh_samp (sc : Scheme) (c : Cfg7) (hy : Hyp7 sc c) (g : ℕ) (hg : g < 4) :
    ∀ q ∈ c.samp g, |sh sc g q.1 q.2| ≤ 1 := by
  intro q hq
  interval_cases g
  · rw [mem_sB (show q ∈ c.sB from hq)]; exact hy.shB
  · obtain ⟨i, rfl⟩ := mem_sO (show q ∈ c.sO from hq); exact hy.shO i
  · obtain ⟨i, rfl⟩ := mem_sBO (show q ∈ c.sBO from hq); exact hy.shBO i
  · obtain ⟨i, j, hij, rfl⟩ := mem_sOO (show q ∈ c.sOO from hq); exact hy.shOO i j hij

theorem chord_psd (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc (4 + g) basis w) = true) (hg : g < 4)
    (hW : W.getD w [] = [((0, 0, 0), 1), ((1, 0, 0), σ)]) (hσ : σ = 1 ∨ σ = -1) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply loc_psd (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem7 sc h c hy.good) W cols rows n (4 + g) basis w hok
  intro q hq
  have h1 : ¬ 4 + g < 4 := by omega
  have h2 : 4 + g - 4 = g := by omega
  simp only [Sx, Ox, Cx, if_neg h1, h2] at hq ⊢
  rw [hW]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  have hd := chd_pos q.1 q.2 (hy.good g hg q hq)
  have hb := abs_le.mp (sh_samp sc c hy g hg q hq)
  apply mul_nonneg (by positivity)
  rcases hσ with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]

/-- Local blocks on the `(b, o)` pairs. -/
theorem bo_psd (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hw : ∀ i : Fin 10, 0 ≤ ev3 (W.getD w []) (nx sc 0 (dot3 c.y c.b)) (nx sc 1 (dot3 c.y (c.o i)))
      (nx sc 2 (dot3 c.b (c.o i)))) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply loc_psd (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem7 sc h c hy.good) W cols rows n 2 basis w hok
  intro q hq
  simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 4 by norm_num)] at hq ⊢
  obtain ⟨i, rfl⟩ := mem_sBO (show q ∈ c.sBO from hq)
  rw [crdG2, one_mul]
  exact hw i

/-- Local blocks on the ordered distinct `(o, o')` pairs. -/
theorem oo_psd (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 3 basis w) = true)
    (hw : ∀ i j : Fin 10, j ≠ i → 0 ≤ ev3 (W.getD w []) (nx sc 1 (dot3 c.y (c.o i))) (nx sc 1 (dot3 c.y (c.o j)))
      (nx sc 3 (dot3 (c.o i) (c.o j)))) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply loc_psd (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem7 sc h c hy.good) W cols rows n 3 basis w hok
  intro q hq
  simp only [Sx, Ox, Cx, if_pos (show (3 : ℕ) < 4 by norm_num)] at hq ⊢
  obtain ⟨i, j, hij, rfl⟩ := mem_sOO (show q ∈ c.sOO from hq)
  rw [crdG3, one_mul]
  exact hw i j hij

theorem uvtBO_val (sc : Scheme) (h : SC7 sc) (c : Cfg7) (i : Fin 10) :
    ev3 (uvt sc 0 1 2).u (nx sc 0 (dot3 c.y c.b)) (nx sc 1 (dot3 c.y (c.o i))) (nx sc 2 (dot3 c.b (c.o i))) =
      dot3 c.y c.b ∧
    ev3 (uvt sc 0 1 2).v (nx sc 0 (dot3 c.y c.b)) (nx sc 1 (dot3 c.y (c.o i))) (nx sc 2 (dot3 c.b (c.o i))) =
      dot3 c.y (c.o i) ∧
    ev3 (uvt sc 0 1 2).t (nx sc 0 (dot3 c.y c.b)) (nx sc 1 (dot3 c.y (c.o i))) (nx sc 2 (dot3 c.b (c.o i))) =
      dot3 c.b (c.o i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 1 1 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 2 2 (h.pos 2 (by norm_num)).1 _ _ _ _ (by simp)

theorem uvtOO_val (sc : Scheme) (h : SC7 sc) (c : Cfg7) (i j : Fin 10) :
    ev3 (uvt sc 1 1 3).u (nx sc 1 (dot3 c.y (c.o i))) (nx sc 1 (dot3 c.y (c.o j))) (nx sc 3 (dot3 (c.o i) (c.o j))) =
      dot3 c.y (c.o i) ∧
    ev3 (uvt sc 1 1 3).v (nx sc 1 (dot3 c.y (c.o i))) (nx sc 1 (dot3 c.y (c.o j))) (nx sc 3 (dot3 (c.o i) (c.o j))) =
      dot3 c.y (c.o j) ∧
    ev3 (uvt sc 1 1 3).t (nx sc 1 (dot3 c.y (c.o i))) (nx sc 1 (dot3 c.y (c.o j))) (nx sc 3 (dot3 (c.o i) (c.o j))) =
      dot3 (c.o i) (c.o j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ev3_crd3 sc 1 0 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 1 1 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 3 2 (h.pos 3 (by norm_num)).1 _ _ _ _ (by simp)

theorem mass_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true) (hW : W.getD w [] = one3) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i; rw [hW, ev3_one]; norm_num

theorem mass_oo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 3 basis w) = true) (hW : W.getD w [] = one3) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply oo_psd sc h c hy W cols rows n basis w hok
  intro i j _; rw [hW, ev3_one]; norm_num

theorem det_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 1 2).det) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i
  obtain ⟨hu, hv, ht⟩ := uvtBO_val sc h c i
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  have g := Thomson.Cap55.gram_det_nonneg c.y c.b (c.o i) hy.unitY hy.unitB (hy.unitO i)
  nlinarith [g]

theorem det_oo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = (uvt sc 1 1 3).det) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply oo_psd sc h c hy W cols rows n basis w hok
  intro i j _
  obtain ⟨hu, hv, ht⟩ := uvtOO_val sc h c i j
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  have g := Thomson.Cap55.gram_det_nonneg c.y (c.o i) (c.o j) hy.unitY (hy.unitO i) (hy.unitO j)
  nlinarith [g]

theorem int_ev (x y z : ℝ) :
    ev3 [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)] x y z = 1 - x ^ 2 ∧
    ev3 [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)] x y z = 1 - y ^ 2 ∧
    ev3 [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)] x y z = 1 - z ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_two]
     push_cast; ring)

theorem one_sub_sq_nonneg (x : ℝ) (h : |x| ≤ 1) : 0 ≤ 1 - x ^ 2 := by
  have := abs_le.mp h; nlinarith [this.1, this.2]

theorem int0_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i; rw [hW, (int_ev _ _ _).1]; exact one_sub_sq_nonneg _ hy.hB

theorem int1_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i; rw [hW, (int_ev _ _ _).2.1]; exact one_sub_sq_nonneg _ (hy.hO i)

theorem int2_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i; rw [hW, (int_ev _ _ _).2.2]; exact one_sub_sq_nonneg _ (hy.hBO i)

theorem int0_oo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply oo_psd sc h c hy W cols rows n basis w hok
  intro i j _; rw [hW, (int_ev _ _ _).1]; exact one_sub_sq_nonneg _ (hy.hO i)

theorem int2_oo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply oo_psd sc h c hy W cols rows n basis w hok
  intro i j hij; rw [hW, (int_ev _ _ _).2.2]; exact one_sub_sq_nonneg _ (hy.hOO i j hij)

/-- `u - v ≥ 0`: the marked site is the highest. -/
theorem out_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = ev3 (uvt sc 0 1 2).u x y z - ev3 (uvt sc 0 1 2).v x y z) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i
  obtain ⟨hu, hv, -⟩ := uvtBO_val sc h c i
  rw [hW, hu, hv]; linarith [hy.hout i]

theorem lat_bo (sc : Scheme) (h : SC7 sc) (c : Cfg7) (hy : Hyp7 sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply bo_psd sc h c hy W cols rows n basis w hok
  intro i
  rw [hW]
  have hi := abs_le.mp hy.hB; have hj := abs_le.mp (hy.hO i)
  apply mul_nonneg
  · rcases h1 with rfl | rfl <;> push_cast <;> linarith [hi.1, hi.2]
  · rcases h2 with rfl | rfl <;> push_cast <;> linarith [hj.1, hj.2]

end Thomson.Cap7
