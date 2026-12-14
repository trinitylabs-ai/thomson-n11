import CapCeil.Cap55Inst

/-! # Empty 55° cap, part 2: positivity of the chord and support blocks (Claude, 2026-12-12) -/

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem mem_sA {c : PoleCfg} {q : V3 × V3} (h : q ∈ c.sA) : ∃ i, q = (c.y, c.p i) := by
  simp only [PoleCfg.sA, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h; exact ⟨i, rfl⟩

theorem mem_sP {c : PoleCfg} {q : V3 × V3} (h : q ∈ c.sP) : ∃ i j, j ≠ i ∧ q = (c.p i, c.p j) := by
  simp only [PoleCfg.sP, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨i, _, j, ⟨_, hj⟩, rfl⟩ := h
  exact ⟨i, j, by simpa using hj, rfl⟩

/-- Geometric hypotheses in normalised coordinates. -/
structure Hyp (sc : Scheme) (c : PoleCfg) : Prop where
  unitY : dot3 c.y c.y = 1
  unitP : ∀ i, dot3 (c.p i) (c.p i) = 1
  hts : ∀ i, |nx sc 0 (dot3 c.y (c.p i))| ≤ 1
  dts : ∀ i j, j ≠ i → |nx sc 1 (dot3 (c.p i) (c.p j))| ≤ 1
  shA : ∀ i, |sh sc 0 c.y (c.p i)| ≤ 1
  shP : ∀ i j, j ≠ i → |sh sc 1 (c.p i) (c.p j)| ≤ 1
  good : Good c

theorem sh_samp (sc : Scheme) (c : PoleCfg) (hy : Hyp sc c) (g : ℕ) (hg : g < 2) :
    ∀ q ∈ c.samp g, |sh sc g q.1 q.2| ≤ 1 := by
  intro q hq
  by_cases h0 : g = 0
  · subst h0; obtain ⟨i, rfl⟩ := mem_sA hq; exact hy.shA i
  · have h1 : g = 1 := by omega
    subst h1; obtain ⟨i, j, hij, rfl⟩ := mem_sP hq; exact hy.shP i j hij

theorem chord_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc (2 + g) basis w) = true) (hg : g < 2)
    (hW : W.getD w [] = [((0, 0, 0), 1), ((1, 0, 0), σ)]) (hσ : σ = 1 ∨ σ = -1) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply loc_psd (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem55 sc h c hy.good) W cols rows n (2 + g) basis w hok
  intro q hq
  have h1 : ¬ 2 + g < 2 := by omega
  have h2 : 2 + g - 2 = g := by omega
  simp only [Sx, Ox, Cx, if_neg h1, h2] at hq ⊢
  rw [hW]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  have hd := chd_pos q.1 q.2 (hy.good g hg q hq)
  have hb := abs_le.mp (sh_samp sc c hy g hg q hq)
  apply mul_nonneg (by positivity)
  rcases hσ with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]

/-- Pair-type local blocks with a weight that is nonnegative on every pair sample. -/
theorem pair_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true)
    (hw : ∀ i j : Fin 11, j ≠ i → 0 ≤ ev3 (W.getD w []) (nx sc 0 (dot3 c.y (c.p i))) (nx sc 0 (dot3 c.y (c.p j)))
      (nx sc 1 (dot3 (c.p i) (c.p j)))) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply loc_psd (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem55 sc h c hy.good) W cols rows n 1 basis w hok
  intro q hq
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 2 by norm_num)] at hq ⊢
  have hq' : q ∈ c.sP := hq
  obtain ⟨i, j, hij, rfl⟩ := mem_sP hq'
  simp only [crdG, if_neg (show ¬ (1 : ℕ) < 1 by norm_num), one_mul]
  exact hw i j hij

/-- The mixed coordinates evaluate back to the actual dots. -/
theorem uvt_val (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (i j : Fin 11) :
    ev3 (uvt sc 0 0 1).u (nx sc 0 (dot3 c.y (c.p i))) (nx sc 0 (dot3 c.y (c.p j))) (nx sc 1 (dot3 (c.p i) (c.p j))) =
      dot3 c.y (c.p i) ∧
    ev3 (uvt sc 0 0 1).v (nx sc 0 (dot3 c.y (c.p i))) (nx sc 0 (dot3 c.y (c.p j))) (nx sc 1 (dot3 (c.p i) (c.p j))) =
      dot3 c.y (c.p j) ∧
    ev3 (uvt sc 0 0 1).t (nx sc 0 (dot3 c.y (c.p i))) (nx sc 0 (dot3 c.y (c.p j))) (nx sc 1 (dot3 (c.p i) (c.p j))) =
      dot3 (c.p i) (c.p j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 0 1 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc 1 2 (h.pos 1 (by norm_num)).1 _ _ _ _ (by simp)

theorem gram_det_nonneg (x y z : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) (hz : dot3 z z = 1) :
    0 ≤ 1 + 2 * dot3 x y * dot3 x z * dot3 y z - dot3 x y ^ 2 - dot3 x z ^ 2 - dot3 y z ^ 2 := by
  have key : dot3 x x * dot3 y y * dot3 z z + 2 * dot3 x y * dot3 x z * dot3 y z - dot3 x x * dot3 y z ^ 2 -
      dot3 y y * dot3 x z ^ 2 - dot3 z z * dot3 x y ^ 2 =
      (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)) ^ 2 := by
    simp only [dot3, Fin.sum_univ_three]; ring
  rw [hx, hy, hz] at key
  nlinarith [key, sq_nonneg (x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0))]

theorem det_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 0 1).det) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply pair_psd sc h c hy W cols rows n basis w hok
  intro i j _
  obtain ⟨hu, hv, ht⟩ := uvt_val sc h c i j
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  have g := gram_det_nonneg c.y (c.p i) (c.p j) hy.unitY (hy.unitP i) (hy.unitP j)
  nlinarith [g]

theorem bnd0_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply pair_psd sc h c hy W cols rows n basis w hok
  intro i j _
  rw [hW]
  have hb := abs_le.mp (hy.hts i)
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_two]
  push_cast; nlinarith [hb.1, hb.2]

theorem bnd2_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply pair_psd sc h c hy W cols rows n basis w hok
  intro i j hij
  rw [hW]
  have hb := abs_le.mp (hy.dts i j hij)
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_two]
  push_cast; nlinarith [hb.1, hb.2]

theorem face_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply pair_psd sc h c hy W cols rows n basis w hok
  intro i j _
  rw [hW]
  have hi := abs_le.mp (hy.hts i); have hj := abs_le.mp (hy.hts j)
  apply mul_nonneg
  · rcases h1 with rfl | rfl <;> push_cast <;> linarith [hi.1, hi.2]
  · rcases h2 with rfl | rfl <;> push_cast <;> linarith [hj.1, hj.2]

theorem mass_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 1 basis w) = true) (hW : W.getD w [] = one3) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  apply pair_psd sc h c hy W cols rows n basis w hok
  intro i j _; rw [hW, ev3_one]; norm_num

end Thomson.Cap55
