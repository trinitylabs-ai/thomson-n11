import CapCeil.Cap3Inst

/-! # Active-triangle `(3, 8)` + `native3` localizer PSD blocks (`Cap3Psd`)

Pure-kernel proofs (`0 sorry`, `0 native_decide`, `0 custom axiom`) of positive semidefiniteness for:
- Chord blocks `B, O, BB, BO, OO` (`st = 5..9`).
- Pair measure blocks `BB, BO, OO` (`st = 2..4`), including rational `(1, ±1)` even/odd basis splits on `OO`.
- Enclosing rank-1 cosine-sum block `enclosing:cosine_sum` (`4s² - 1 - 3t` averaged over `BB`, via `tri_cosine_sum`).
- `native3` triple localizers `BBB, BBO, BOO, OOO` (`st = 10..13`): `mass`, `determinant`, `dot_interval_{0,1,2}`,
  `BBB:circumradius_lower`, `BBB:circumradius_upper` (via `tri_circumradius`), and `BBB:barycentric` (via `tri_barycentric`). -/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Geometric & combinatorial helpers for `BBB` and `enclosing:cosine_sum` -/

theorem triD_nonneg (b1 b2 b3 : V3) (hb1 : dot3 b1 b1 = 1) (hb2 : dot3 b2 b2 = 1) (hb3 : dot3 b3 b3 = 1) :
    0 ≤ triD (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) := by
  let w : V3 := cr3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k)
  have eL : dot3 w w =
      dot3 (fun k => b2 k - b1 k) (fun k => b2 k - b1 k) *
        dot3 (fun k => b3 k - b1 k) (fun k => b3 k - b1 k) -
      (dot3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k)) ^ 2 := by
    simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
  have d12 : dot3 (fun k => b2 k - b1 k) (fun k => b2 k - b1 k) = 2 - 2 * dot3 b1 b2 := by
    simp only [dot3, Fin.sum_univ_three] at hb1 hb2 ⊢; linear_combination hb1 + hb2
  have d13 : dot3 (fun k => b3 k - b1 k) (fun k => b3 k - b1 k) = 2 - 2 * dot3 b1 b3 := by
    simp only [dot3, Fin.sum_univ_three] at hb1 hb3 ⊢; linear_combination hb1 + hb3
  have d23 : dot3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k) =
      1 - dot3 b1 b2 - dot3 b1 b3 + dot3 b2 b3 := by
    simp only [dot3, Fin.sum_univ_three] at hb1 ⊢; linear_combination hb1
  have htri : triD (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) = dot3 w w := by
    unfold triD; rw [eL, d12, d13, d23]; ring
  rw [htri]
  exact dot3_self_nonneg w

theorem perm3_univ (a0 a1 a2 : Fin 3) (h01 : a1 ≠ a0) (h02 : a2 ≠ a0) (h12 : a2 ≠ a1) :
    ({a0, a1, a2} : Finset (Fin 3)) = Finset.univ := by
  revert a0 a1 a2 h01 h02 h12; decide

theorem perm3_sum (a0 a1 a2 : Fin 3) (h01 : a1 ≠ a0) (h02 : a2 ≠ a0) (h12 : a2 ≠ a1) (F : Fin 3 → ℝ) :
    F a0 + F a1 + F a2 = ∑ a : Fin 3, F a := by
  rw [← perm3_univ a0 a1 a2 h01 h02 h12,
      Finset.sum_insert (by simp [h01.symm, h02.symm]),
      Finset.sum_insert (by simp [h12.symm]),
      Finset.sum_singleton]
  ring

theorem avg_sBB_sym (c : Cfg3) (F : V3 → V3 → ℝ) (hF : ∀ u v, F u v = F v u) :
    avg c.sBB (fun q => F q.1 q.2) =
      (F (c.b 0) (c.b 1) + F (c.b 0) (c.b 2) + F (c.b 1) (c.b 2)) / 3 := by
  rw [Cfg3.avg_sBB]
  simp only [Fin.sum_univ_three]
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (2 : Fin 3) ≠ 0 := by decide
  have h10 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [if_neg (not_not.mpr rfl), if_pos h01, if_pos h02,
      if_pos h10, if_neg (not_not.mpr rfl), if_pos h12,
      if_pos h20, if_pos h21, if_neg (not_not.mpr rfl)]
  rw [hF (c.b 1) (c.b 0), hF (c.b 2) (c.b 0), hF (c.b 2) (c.b 1)]
  ring

/-! ## Generic linear-basis localizer (`linParts`, `loc_lin_psd`) for rational `(1, ±1)` even/odd splits -/

def linParts (g w : ℕ) (basis : List CS3) (i j : ℕ) : List Part :=
  (basis.getD i []).flatMap (fun e1 =>
    (basis.getD j []).map (fun e2 => ⟨e1.2 * e2.2, g, e1.1, e2.1, w⟩))

theorem avg_list_sum {α β : Type*} (S : List α) (L : List β) (F : β → α → ℝ) :
    (L.map (fun b => avg S (F b))).sum = avg S (fun s => (L.map (fun b => F b s)).sum) := by
  induction L with
  | nil => simp [avg_zero]
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih, ← avg_add]

theorem linParts_val {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (W : List CS3) (g w : ℕ) (basis : List CS3) (i j : ℕ) :
    ((linParts g w basis i j).map (partVal S ω crd W)).sum =
      avg (S g) (fun s => ω g s * ev3 (W.getD w []) (crd g s).1 (crd g s).2.1 (crd g s).2.2 *
        ev3 (basis.getD i []) (crd g s).1 (crd g s).2.1 (crd g s).2.2 *
        ev3 (basis.getD j []) (crd g s).1 (crd g s).2.1 (crd g s).2.2) := by
  unfold linParts
  rw [List.map_flatMap, sum_flatMap']
  have hinner : ∀ e1 : K3 × ℚ,
      (((basis.getD j []).map (fun e2 => (⟨e1.2 * e2.2, g, e1.1, e2.1, w⟩ : Part))).map (partVal S ω crd W)).sum =
      avg (S g) (fun s => ω g s * ev3 (W.getD w []) (crd g s).1 (crd g s).2.1 (crd g s).2.2 *
        ((e1.2 : ℝ) * m3 e1.1 (crd g s).1 (crd g s).2.1 (crd g s).2.2) *
        ev3 (basis.getD j []) (crd g s).1 (crd g s).2.1 (crd g s).2.2) := by
    intro e1
    rw [List.map_map]
    have hstep : ∀ e2 : K3 × ℚ,
        (partVal S ω crd W ∘ fun e2 : K3 × ℚ => (⟨e1.2 * e2.2, g, e1.1, e2.1, w⟩ : Part)) e2 =
        avg (S g) (fun s => (ω g s * ev3 (W.getD w []) (crd g s).1 (crd g s).2.1 (crd g s).2.2 *
          ((e1.2 : ℝ) * m3 e1.1 (crd g s).1 (crd g s).2.1 (crd g s).2.2)) *
          ((e2.2 : ℝ) * m3 e2.1 (crd g s).1 (crd g s).2.1 (crd g s).2.2)) := by
      intro e2
      dsimp only [Function.comp_apply, partVal]
      rw [← avg_mul]
      apply avg_congr; intro s _; push_cast; ring
    rw [sum_map_congr _ _ _ (fun e2 _ => hstep e2), avg_list_sum]
    apply avg_congr; intro s _
    unfold ev3
    exact sum_map_mul_l (basis.getD j []) _ _
  rw [sum_map_congr _ _ _ (fun e1 _ => hinner e1), avg_list_sum]
  apply avg_congr; intro s _
  rw [sum_map_mul_r (basis.getD i []), sum_map_mul_l (basis.getD i [])]
  rfl

theorem loc_lin_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n g w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts g w basis i j)
    (hw : ∀ q ∈ Sx3 c g, 0 ≤ Ox3 g q * ev3 (W.getD w []) (Cx3 sc c g q).1 (Cx3 sc c g q).2.1 (Cx3 sc c g q).2.2) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply matOf_psd rows cols (ext (yv3 sc nt c)) n (Sx3 c g)
    (fun q => Ox3 g q * ev3 (W.getD w []) (Cx3 sc c g q).1 (Cx3 sc c g q).2.1 (Cx3 sc c g q).2.2)
    (fun i q => ev3 (basis.getD i []) (Cx3 sc c g q).1 (Cx3 sc c g q).2.1 (Cx3 sc c g q).2.2)
    hw
  intro i j hij hj
  rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
        W cols rows n (.gen P) hok hij hj]
  simp only [BSpec.parts, hP j hj i hij, linParts_val]

/-! ## Chord blocks (`st = 5 + g`, `g < 5`) -/

theorem chord3_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ) (σ : ℚ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (5 + g) basis w) = true) (hg : g < 5)
    (hW : W.getD w [] = [((0, 0, 0), 1), ((1, 0, 0), σ)]) (hσ : σ = 1 ∨ σ = -1) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_psd (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
    W cols rows n (5 + g) basis w hok
  intro q hq
  have h10 : 5 + g < 10 := by omega
  have h5 : ¬ 5 + g < 5 := by omega
  have hsub : 5 + g - 5 = g := by omega
  simp only [Sx3, Ox3, Cx3, if_pos h10, if_neg h5, hsub, List.mem_map] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  rw [hW]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  have hd := chd_pos p.1 p.2 (hy.good.1 g hg p hp)
  have hb := abs_le.mp (sh_samp3 sc c hy g hg p hp)
  apply mul_nonneg (by positivity)
  rcases hσ with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]

/-! ## Base pair & triple localizer wrappers -/

theorem bb_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hw : ∀ a a' : Fin 3, a' ≠ a →
      0 ≤ ev3 (W.getD w []) (nx sc 0 (dot3 c.y (c.b a))) (nx sc 0 (dot3 c.y (c.b a')))
        (nx sc 2 (dot3 (c.b a) (c.b a')))) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_psd (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
    W cols rows n 2 basis w hok
  intro q hq
  simp only [Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    List.mem_map] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨a, a', hne, rfl⟩ := mem_sBB (show p ∈ c.sBB from hp)
  simp only [crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), one_mul]
  exact hw a a' hne

theorem bo3_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hw : ∀ (a : Fin 3) (m : Fin 8),
      0 ≤ ev3 (W.getD w []) (nx sc 0 (dot3 c.y (c.b a))) (nx sc 1 (dot3 c.y (c.o m)))
        (nx sc 3 (dot3 (c.b a) (c.o m)))) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_psd (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
    W cols rows n 3 basis w hok
  intro q hq
  simp only [Sx3, Ox3, Cx3, if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    List.mem_map] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨a, m, rfl⟩ := mem_sBO3 (show p ∈ c.sBO from hp)
  simp only [crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num), one_mul]
  exact hw a m

theorem oo3_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hw : ∀ m m' : Fin 8, m' ≠ m →
      0 ≤ ev3 (W.getD w []) (nx sc 1 (dot3 c.y (c.o m))) (nx sc 1 (dot3 c.y (c.o m')))
        (nx sc 4 (dot3 (c.o m) (c.o m')))) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_psd (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
    W cols rows n 4 basis w hok
  intro q hq
  simp only [Sx3, Ox3, Cx3, if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    List.mem_map] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨m, m', hne, rfl⟩ := mem_sOO3 (show p ∈ c.sOO from hp)
  simp only [crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num), one_mul]
  exact hw m m' hne

theorem oo3_lin_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts 4 w basis i j)
    (hw : ∀ m m' : Fin 8, m' ≠ m →
      0 ≤ ev3 (W.getD w []) (nx sc 1 (dot3 c.y (c.o m))) (nx sc 1 (dot3 c.y (c.o m')))
        (nx sc 4 (dot3 (c.o m) (c.o m')))) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_lin_psd sc h nt c hy W cols rows n 4 w basis P hok hP
  intro q hq
  simp only [Sx3, Ox3, Cx3, if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    List.mem_map] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨m, m', hne, rfl⟩ := mem_sOO3 (show p ∈ c.sOO from hp)
  simp only [crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num), one_mul]
  exact hw m m' hne

theorem tr_psd (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hw : ∀ q ∈ c.tsamp tg,
      0 ≤ ev3 (W.getD w []) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply loc_psd (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
    W cols rows n (10 + tg) basis w hok
  intro q hq
  have h10 : ¬ 10 + tg < 10 := by omega
  have h5 : ¬ 10 + tg < 5 := by omega
  have hsub : 10 + tg - 10 = tg := by omega
  simp only [Sx3, Ox3, Cx3, if_neg h10, if_neg h5, hsub, one_mul] at hq ⊢
  exact hw q hq

/-! ## Coordinate evaluation helpers -/

theorem uvt3_val (sc : Scheme) (h : SC3 sc) (ga gb gt : ℕ)
    (ha : ga < 5) (hb : gb < 5) (ht : gt < 5) (U V T : ℝ) :
    ev3 (uvt sc ga gb gt).u (nx sc ga U) (nx sc gb V) (nx sc gt T) = U ∧
    ev3 (uvt sc ga gb gt).v (nx sc ga U) (nx sc gb V) (nx sc gt T) = V ∧
    ev3 (uvt sc ga gb gt).t (nx sc ga U) (nx sc gb V) (nx sc gt T) = T :=
  ⟨ev3_crd3 sc ga 0 (h.pos ga ha).1 _ _ _ _ (by simp),
   ev3_crd3 sc gb 1 (h.pos gb hb).1 _ _ _ _ (by simp),
   ev3_crd3 sc gt 2 (h.pos gt ht).1 _ _ _ _ (by simp)⟩

/-! ## Concrete pair localizer PSD theorems (`BB, BO, OO`) -/

theorem mass_bb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = one3) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bb_psd sc h nt c hy W cols rows n basis w hok (fun _ _ _ => by rw [hW, ev3_one]; norm_num)

theorem det_bb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 0 2).det) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply bb_psd sc h nt c hy W cols rows n basis w hok; intro a a' _
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
    (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a'))
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  exact Thomson.Cap55.gram_det_nonneg c.y (c.b a) (c.b a') hy.unitY (hy.unitB a) (hy.unitB a')

theorem int0_bb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bb_psd sc h nt c hy W cols rows n basis w hok (fun a _ _ => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).1]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hB a))

theorem int2_bb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bb_psd sc h nt c hy W cols rows n basis w hok (fun a a' hne => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.2]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hBB a a' hne))

theorem mass_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = one3) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bo3_psd sc h nt c hy W cols rows n basis w hok (fun _ _ => by rw [hW, ev3_one]; norm_num)

theorem det_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 1 3).det) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply bo3_psd sc h nt c hy W cols rows n basis w hok; intro a m
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
    (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m))
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  exact Thomson.Cap55.gram_det_nonneg c.y (c.b a) (c.o m) hy.unitY (hy.unitB a) (hy.unitO m)

theorem int0_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bo3_psd sc h nt c hy W cols rows n basis w hok (fun a _ => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).1]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hB a))

theorem int1_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bo3_psd sc h nt c hy W cols rows n basis w hok (fun _ m => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.1]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hO m))

theorem int2_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  bo3_psd sc h nt c hy W cols rows n basis w hok (fun a m => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.2]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hBO a m))

theorem out_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = ev3 (uvt sc 0 1 3).u x y z - ev3 (uvt sc 0 1 3).v x y z) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply bo3_psd sc h nt c hy W cols rows n basis w hok; intro a m
  obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
    (dot3 c.y (c.b a)) (dot3 c.y (c.o m)) (dot3 (c.b a) (c.o m))
  rw [hW, hu, hv, hy.hsB a]; linarith [hy.hout m]

theorem lat_bo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 3 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply bo3_psd sc h nt c hy W cols rows n basis w hok; intro a m
  rw [hW]
  have hi := abs_le.mp (hy.hB a); have hj := abs_le.mp (hy.hO m)
  apply mul_nonneg
  · rcases h1 with rfl | rfl <;> push_cast <;> linarith [hi.1, hi.2]
  · rcases h2 with rfl | rfl <;> push_cast <;> linarith [hj.1, hj.2]

/-- Pointwise positivity of `OO` weights (`mass`, `det`, `int0`, `int2`, `lat`), shared by `.loc` and `:even`/`:odd`. -/
theorem oo_det_nn (sc : Scheme) (h : SC3 sc) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (W : List CS3) (w : ℕ)
    (hW : W.getD w [] = (uvt sc 1 1 4).det) (m m' : Fin 8) :
    0 ≤ ev3 (W.getD w []) (nx sc 1 (dot3 c.y (c.o m))) (nx sc 1 (dot3 c.y (c.o m')))
      (nx sc 4 (dot3 (c.o m) (c.o m'))) := by
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num)
    (dot3 c.y (c.o m)) (dot3 c.y (c.o m')) (dot3 (c.o m) (c.o m'))
  rw [hW, ev3_det _ _ _ _ _ _ _ hu hv ht]
  exact Thomson.Cap55.gram_det_nonneg c.y (c.o m) (c.o m') hy.unitY (hy.unitO m) (hy.unitO m')

theorem oo_lat_nn (sc : Scheme) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (W : List CS3) (w : ℕ)
    (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) (m m' : Fin 8) :
    0 ≤ ev3 (W.getD w []) (nx sc 1 (dot3 c.y (c.o m))) (nx sc 1 (dot3 c.y (c.o m')))
      (nx sc 4 (dot3 (c.o m) (c.o m'))) := by
  rw [hW]
  have hi := abs_le.mp (hy.hO m); have hj := abs_le.mp (hy.hO m')
  apply mul_nonneg
  · rcases h1 with rfl | rfl <;> push_cast <;> linarith [hi.1, hi.2]
  · rcases h2 with rfl | rfl <;> push_cast <;> linarith [hj.1, hj.2]

theorem mass_oo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hW : W.getD w [] = one3) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_psd sc h nt c hy W cols rows n basis w hok (fun _ _ _ => by rw [hW, ev3_one]; norm_num)

theorem mass_oo3_lin (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts 4 w basis i j)
    (hW : W.getD w [] = one3) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_lin_psd sc h nt c hy W cols rows n w basis P hok hP (fun _ _ _ => by rw [hW, ev3_one]; norm_num)

theorem det_oo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hW : W.getD w [] = (uvt sc 1 1 4).det) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_psd sc h nt c hy W cols rows n basis w hok (fun m m' _ => oo_det_nn sc h c hy W w hW m m')

theorem det_oo3_lin (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts 4 w basis i j)
    (hW : W.getD w [] = (uvt sc 1 1 4).det) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_lin_psd sc h nt c hy W cols rows n w basis P hok hP (fun m m' _ => oo_det_nn sc h c hy W w hW m m')

theorem int0_oo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_psd sc h nt c hy W cols rows n basis w hok (fun m _ _ => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).1]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hO m))

theorem int2_oo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_psd sc h nt c hy W cols rows n basis w hok (fun m m' hne => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.2]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hOO m m' hne))

theorem int2_oo3_lin (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts 4 w basis i j)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_lin_psd sc h nt c hy W cols rows n w basis P hok hP (fun m m' hne => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.2]; exact Thomson.Cap7.one_sub_sq_nonneg _ (hy.hOO m m' hne))

theorem lat_oo3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 4 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_psd sc h nt c hy W cols rows n basis w hok (fun m m' _ => oo_lat_nn sc c hy W w s1 s2 h1 h2 hW m m')

theorem lat_oo3_lin (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n w : ℕ) (basis : List CS3)
    (P : List (List (List Part)))
    (s1 s2 : ℚ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = linParts 4 w basis i j)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z = (1 + s1 * x) * (1 + s2 * y)) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  oo3_lin_psd sc h nt c hy W cols rows n w basis P hok hP
    (fun m m' _ => oo_lat_nn sc c hy W w s1 s2 h1 h2 hW m m')

/-! ## Rank-1 `enclosing:cosine_sum` block on `BB` -/

theorem cossum_bb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (lam : Fin 3 → ℝ) (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 2 basis w) = true)
    (hbasis : ∀ i < n, (basis.getD i (0, 0, 0)).2.1 = 0 ∧ (basis.getD i (0, 0, 0)).2.2 = 0)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z =
      4 * ev3 (uvt sc 0 0 2).u x y z ^ 2 - 1 - 3 * ev3 (uvt sc 0 0 2).t x y z) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  set xs := nx sc 0 s
  set C := 4 * s ^ 2 - 1 - (dot3 (c.b 0) (c.b 1) + dot3 (c.b 0) (c.b 2) + dot3 (c.b 1) (c.b 2))
  set φ : ℕ → ℝ := fun i => cheb (basis.getD i (0, 0, 0)).1 xs
  have hC_nn : 0 ≤ C := by
    have hsum : lam 0 + lam 1 + lam 2 = 1 := by simpa [Fin.sum_univ_three] using hlam1
    have hc3 : ∀ k : Fin 3, lam 0 * c.b 0 k + lam 1 * c.b 1 k + lam 2 * c.b 2 k = s * c.y k := by
      intro k; simpa [Fin.sum_univ_three] using hcomb k
    exact tri_cosine_sum c.y (c.b 0) (c.b 1) (c.b 2) s (lam 0) (lam 1) (lam 2)
      hy.unitY (hy.unitB 0) (hy.unitB 1) (hy.unitB 2) (hy.hsB 0) (hy.hsB 1) (hy.hsB 2)
      (hlam0 0) (hlam0 1) (hlam0 2) hsum hc3
  have hent : ∀ i j, i ≤ j → j < n →
      rval (rowAt rows i j) (fun k => ext (yv3 sc nt c) (cols.getD k 0)) = C * φ i * φ j := by
    intro i j hij hj
    have hi : i < n := lt_of_le_of_lt hij hj
    rw [blockOK_entry (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good)
          W cols rows n _ hok hij hj]
    simp only [BSpec.parts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    simp only [Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
      avg_map, show c.samp 2 = c.sBB from rfl, one_mul, Rat.cast_one]
    have hpt : ∀ q ∈ c.sBB,
        ev3 (W.getD w []) (crdG3 sc c 2 q).1 (crdG3 sc c 2 q).2.1 (crdG3 sc c 2 q).2.2 *
          m3 (basis.getD i (0, 0, 0)) (crdG3 sc c 2 q).1 (crdG3 sc c 2 q).2.1 (crdG3 sc c 2 q).2.2 *
          m3 (basis.getD j (0, 0, 0)) (crdG3 sc c 2 q).1 (crdG3 sc c 2 q).2.1 (crdG3 sc c 2 q).2.2 =
        (φ i * φ j) * (4 * s ^ 2 - 1 - 3 * dot3 q.1 q.2) := by
      intro q hq
      obtain ⟨a, a', _, rfl⟩ := mem_sBB hq
      simp only [crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), show paL3.getD 2 0 = 0 from rfl,
        show pbL3.getD 2 0 = 0 from rfl]
      obtain ⟨hu, -, ht⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
        (dot3 c.y (c.b a)) (dot3 c.y (c.b a')) (dot3 (c.b a) (c.b a'))
      rw [hW, hu, ht, hy.hsB a]
      unfold m3
      rw [(hbasis i hi).1, (hbasis i hi).2, (hbasis j hj).1, (hbasis j hj).2]
      simp only [cheb_zero, φ, xs]; ring
    rw [avg_congr _ _ _ hpt, avg_mul,
        avg_sBB_sym c (fun u v => 4 * s ^ 2 - 1 - 3 * dot3 u v)
          (fun u v => by dsimp only; rw [Thomson.StarInst7.dot3_comm u v])]
    dsimp only [C]; ring
  intro v
  have hM : ∀ i ∈ range n, ∀ j ∈ range n,
      matOf rows cols (ext (yv3 sc nt c)) i j = C * φ i * φ j := by
    intro i hi j hj
    unfold matOf
    split_ifs with hij
    · exact hent i j hij (Finset.mem_range.mp hj)
    · rw [hent j i (by omega) (Finset.mem_range.mp hi)]; ring
  have hquad : ∑ i ∈ range n, ∑ j ∈ range n, v i * matOf rows cols (ext (yv3 sc nt c)) i j * v j =
      C * (∑ i ∈ range n, v i * φ i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [hM i hi j hj]; ring
  rw [hquad]
  exact mul_nonneg hC_nn (sq_nonneg _)

/-! ## `native3` triple localizer PSD theorems (`BBB, BBO, BOO, OOO`) -/

theorem unit_tsamp3 (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (tg : ℕ) (htg : tg < 4) :
    ∀ q ∈ c.tsamp tg, dot3 q.1 q.1 = 1 ∧ dot3 q.2.1 q.2.1 = 1 ∧ dot3 q.2.2 q.2.2 = 1 := by
  intro q hq
  interval_cases tg
  · obtain ⟨a0, a1, a2, -, -, -, rfl⟩ := mem_sBBB hq; exact ⟨hy.unitB a0, hy.unitB a1, hy.unitB a2⟩
  · obtain ⟨a0, a1, m, -, rfl⟩ := mem_sBBO hq; exact ⟨hy.unitB a0, hy.unitB a1, hy.unitO m⟩
  · obtain ⟨a, m1, m2, -, rfl⟩ := mem_sBOO hq; exact ⟨hy.unitB a, hy.unitO m1, hy.unitO m2⟩
  · obtain ⟨m0, m1, m2, -, -, -, rfl⟩ := mem_sOOO hq; exact ⟨hy.unitO m0, hy.unitO m1, hy.unitO m2⟩

theorem mass_tr (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hW : W.getD w [] = one3) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  tr_psd sc h nt c hy W cols rows n tg basis w hok (fun _ _ => by rw [hW, ev3_one]; norm_num)

theorem det_tr (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (htg : tg < 4)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hW : W.getD w [] = (uvt sc 2 2 2).det) : PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply tr_psd sc h nt c hy W cols rows n tg basis w hok; intro q hq
  obtain ⟨u1, u2, u3⟩ := unit_tsamp3 c hy tg htg q hq
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    (dot3 q.1 q.2.1) (dot3 q.1 q.2.2) (dot3 q.2.1 q.2.2)
  rw [hW]; dsimp only [crdTr]; rw [ev3_det _ _ _ _ _ _ _ hu hv ht]
  exact Thomson.Cap55.gram_det_nonneg q.1 q.2.1 q.2.2 u1 u2 u3

theorem int0_tr (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (htg : tg < 4)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  tr_psd sc h nt c hy W cols rows n tg basis w hok (fun q hq => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).1]
    exact Thomson.Cap7.one_sub_sq_nonneg _ (crd_tsamp3 sc h c hy tg htg q hq).1)

theorem int1_tr (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (htg : tg < 4)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  tr_psd sc h nt c hy W cols rows n tg basis w hok (fun q hq => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.1]
    exact Thomson.Cap7.one_sub_sq_nonneg _ (crd_tsamp3 sc h c hy tg htg q hq).2.1)

theorem int2_tr (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n tg : ℕ) (basis : List K3) (w : ℕ)
    (htg : tg < 4)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc (10 + tg) basis w) = true)
    (hW : W.getD w [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n :=
  tr_psd sc h nt c hy W cols rows n tg basis w hok (fun q hq => by
    rw [hW, (Thomson.Cap7.int_ev _ _ _).2.2]
    exact Thomson.Cap7.one_sub_sq_nonneg _ (crd_tsamp3 sc h c hy tg htg q hq).2.2)

theorem circ_lo_bbb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (SL : ℚ) (hSL0 : 0 ≤ SL) (hSL : (SL : ℝ) ≤ s)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 10 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z =
      det3 (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) -
      (SL : ℝ) ^ 2 * triD (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z)) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply tr_psd sc h nt c hy W cols rows n 0 basis w hok; intro q hq
  obtain ⟨a0, a1, a2, -, -, -, rfl⟩ := mem_sBBB (show q ∈ c.sBBB from hq)
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2))
  dsimp only [crdTr]; rw [hW, hu, hv, ht]
  rw [tri_circumradius c.y (c.b a0) (c.b a1) (c.b a2) s hy.unitY (hy.unitB a0) (hy.unitB a1) (hy.unitB a2)
        (hy.hsB a0) (hy.hsB a1) (hy.hsB a2)]
  have hD := triD_nonneg (c.b a0) (c.b a1) (c.b a2) (hy.unitB a0) (hy.unitB a1) (hy.unitB a2)
  have hSL' : (0 : ℝ) ≤ (SL : ℝ) := by exact_mod_cast hSL0
  have hsq : (SL : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  nlinarith

theorem circ_hi_bbb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (SH : ℚ) (hs0 : 0 ≤ s) (hSH : s ≤ (SH : ℝ))
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 10 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z =
      -det3 (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) +
      (SH : ℝ) ^ 2 * triD (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z)) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply tr_psd sc h nt c hy W cols rows n 0 basis w hok; intro q hq
  obtain ⟨a0, a1, a2, -, -, -, rfl⟩ := mem_sBBB (show q ∈ c.sBBB from hq)
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2))
  dsimp only [crdTr]; rw [hW, hu, hv, ht]
  rw [tri_circumradius c.y (c.b a0) (c.b a1) (c.b a2) s hy.unitY (hy.unitB a0) (hy.unitB a1) (hy.unitB a2)
        (hy.hsB a0) (hy.hsB a1) (hy.hsB a2)]
  have hD := triD_nonneg (c.b a0) (c.b a1) (c.b a2) (hy.unitB a0) (hy.unitB a1) (hy.unitB a2)
  have hsq : s ^ 2 ≤ (SH : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem bary_bbb (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (lam : Fin 3 → ℝ) (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK (mom3 sc nt) (supp3 sc nt) W cols rows n (.loc 10 basis w) = true)
    (hW : ∀ x y z : ℝ, ev3 (W.getD w []) x y z =
      1 + ev3 (uvt sc 2 2 2).t x y z - ev3 (uvt sc 2 2 2).u x y z - ev3 (uvt sc 2 2 2).v x y z) :
    PSDn (matOf rows cols (ext (yv3 sc nt c))) n := by
  apply tr_psd sc h nt c hy W cols rows n 0 basis w hok; intro q hq
  obtain ⟨a0, a1, a2, h01, h02, h12, rfl⟩ := mem_sBBB (show q ∈ c.sBBB from hq)
  obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 2 2 2 (by norm_num) (by norm_num) (by norm_num)
    (dot3 (c.b a0) (c.b a1)) (dot3 (c.b a0) (c.b a2)) (dot3 (c.b a1) (c.b a2))
  dsimp only [crdTr]; rw [hW, hu, hv, ht]
  have hls : lam a0 + lam a1 + lam a2 = 1 :=
    (perm3_sum a0 a1 a2 h01 h02 h12 lam).trans hlam1
  have hcb : ∀ k : Fin 3, lam a0 * c.b a0 k + lam a1 * c.b a1 k + lam a2 * c.b a2 k = s * c.y k :=
    fun k => (perm3_sum a0 a1 a2 h01 h02 h12 (fun a => lam a * c.b a k)).trans (hcomb k)
  exact tri_barycentric c.y (c.b a0) (c.b a1) (c.b a2) s (lam a0) (lam a1) (lam a2)
    hy.unitY (hy.unitB a0) (hy.unitB a1) (hy.unitB a2) (hy.hsB a0) (hy.hsB a1) (hy.hsB a2)
    (hlam0 a0) (hlam0 a1) (hlam0 a2) hls hcb

end Thomson.Cap3
