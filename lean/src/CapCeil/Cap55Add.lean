import CapCeil.Cap55Bv
import CapCeil.CapHighDefs

/-! # Empty 55° cap, part 4: the addition blocks are positive semidefinite (Claude, 2026-12-12)

Block `l` is `[[1, A], [A, B]]` with `A = (1/11) Σ_x P_l(y·p_x)` and
`B = 1/11 + (10/11) avg_{x≠z} P_l(p_x·p_z) = (1/121) Σ_{x,z} P_l(p_x·p_z)`.
With weight `a` at the pole and `b/11` at each site, `a² + 2abA + b²B = Σ_{i,j} w_i w_j P_l(q_i·q_j) ≥ 0`
(Legendre positivity from the addition identity `nrmM (addM l) = []` and the pole Fourier sums). -/

namespace Thomson.CapHigh
open Finset Thomson.Sem Thomson.Recip
open Thomson.StarInst (V3 dot3 qreal)

theorem legP_val (t : ℝ) : ∀ n, pev (legP n).1 t = (Thomson.Cap55.Pl t n).1 ∧
    pev (legP n).2 t = (Thomson.Cap55.Pl t n).2
  | 0 => by simp [legP, Thomson.Cap55.Pl, pev]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := legP_val t n
    refine ⟨by simp only [legP, Thomson.Cap55.Pl]; exact h2, ?_⟩
    simp only [legP, Thomson.Cap55.Pl, pev_padd, pev_pscale, pev, h1, h2]
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem leg_id (l : ℕ) (hadd : nrmM (addM l) = []) (a b c : ℝ) : pev (legC l) c =
    ∑ m ∈ range (l + 1), (wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1) := by
  have h0 : evM (addM l) a b c = 0 := by rw [← evM_nrm, hadd]; rfl
  rw [addM, evM_lin, List.map_append, List.sum_append, List.map_map, lsum_range] at h0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp, evM_uni, pick,
    evM_mul, (evM_RM _ _ _ _).1] at h0
  push_cast at h0
  linarith [h0, show (∑ m ∈ range (l + 1), -(wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1)) =
    -∑ m ∈ range (l + 1), (wA l m : ℝ) * (pev (gD l m) a * pev (gD l m) b * (qreal a b c m).1) by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro m _; ring]

/-- Weighted Legendre positivity on the unit sphere. -/
theorem leg_wpos {n : ℕ} (l : ℕ) (hadd : nrmM (addM l) = []) (hw : ∀ m < l + 1, 0 ≤ wA l m)
    (x : Fin n → V3) (hx : ∀ i, dot3 (x i) (x i) = 1) (w : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * pev (legC l) (dot3 (x i) (x j)) := by
  set E : V3 := ![0, 0, 1]
  have hE : dot3 E E = 1 := by simp [E, Thomson.StarInst.dot3, Fin.sum_univ_three]
  have e : ∑ i, ∑ j, w i * w j * pev (legC l) (dot3 (x i) (x j)) =
      ∑ m ∈ range (l + 1), (wA l m : ℝ) * ∑ i, ∑ j,
        (w i * pev (gD l m) (dot3 E (x i))) * (w j * pev (gD l m) (dot3 E (x j))) *
          (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1 := by
    calc _ = ∑ i, ∑ j, ∑ m ∈ range (l + 1), (wA l m : ℝ) *
          ((w i * pev (gD l m) (dot3 E (x i))) * (w j * pev (gD l m) (dot3 E (x j))) *
            (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [leg_id l hadd (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _; ring
      _ = ∑ m ∈ range (l + 1), ∑ i, ∑ j, (wA l m : ℝ) *
          ((w i * pev (gD l m) (dot3 E (x i))) * (w j * pev (gD l m) (dot3 E (x j))) *
            (qreal (dot3 E (x i)) (dot3 E (x j)) (dot3 (x i) (x j)) m).1) := by
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]; exact Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [e]
  apply Finset.sum_nonneg; intro m hm
  exact mul_nonneg (by exact_mod_cast hw m (Finset.mem_range.mp hm))
    (fourier_pos E hE x hx (fun i => w i * pev (gD l m) (dot3 E (x i))) m)

end Thomson.CapHigh

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem Pl_one : ∀ n, Pl 1 n = (1, 1)
  | 0 => by simp [Pl]
  | n + 1 => by
    have h := Pl_one n
    simp only [Pl, h, Prod.mk.injEq, true_and]
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [div_eq_one_iff_eq this]; ring

theorem Pl_one_fst (n : ℕ) : (Pl 1 n).1 = 1 := by rw [Pl_one]

theorem pev_legC (l : ℕ) (t : ℝ) : Thomson.Recip.pev (Thomson.CapHigh.legC l) t = (Pl t l).1 :=
  (Thomson.CapHigh.legP_val t l).1

theorem sum_cons2 {n : ℕ} (y : V3) (p : Fin n → V3) (a b : ℝ) (G : V3 → V3 → ℝ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (Fin.cons a (fun _ => b) : Fin (n + 1) → ℝ) i *
      (Fin.cons a (fun _ => b) : Fin (n + 1) → ℝ) j * G ((Fin.cons y p : Fin (n + 1) → V3) i) ((Fin.cons y p : Fin (n + 1) → V3) j) =
    a * a * G y y + ∑ j : Fin n, a * b * G y (p j) + ∑ i : Fin n, (b * a * G (p i) y + ∑ j : Fin n, b * b * G (p i) (p j)) := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  try ring

/-- Pole + sites Legendre positivity. -/
theorem leg_pole_sites (l : ℕ) (hadd : Thomson.CapHigh.nrmM (Thomson.CapHigh.addM l) = [])
    (hw : ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m) (c : PoleCfg) (hy : dot3 c.y c.y = 1)
    (hp : ∀ i, dot3 (c.p i) (c.p i) = 1) (a b : ℝ) :
    0 ≤ a * a + 2 * a * b * ((∑ x : Fin 11, (Pl (dot3 c.y (c.p x)) l).1) / 11) +
      b * b * ((∑ x : Fin 11, ∑ z : Fin 11, (Pl (dot3 (c.p x) (c.p z)) l).1) / 121) := by
  have hq : ∀ i : Fin 12, dot3 ((Fin.cons c.y c.p : Fin 12 → V3) i) ((Fin.cons c.y c.p : Fin 12 → V3) i) = 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hy
    · simpa using hp j
  have h := (Thomson.CapHigh.leg_wpos l hadd hw (Fin.cons c.y c.p : Fin 12 → V3) hq
    (Fin.cons a (fun _ => b / 11) : Fin 12 → ℝ)).trans_eq
    (sum_cons2 c.y c.p a (b / 11) (fun u v => Thomson.Recip.pev (Thomson.CapHigh.legC l) (dot3 u v)))
  simp only [pev_legC, hy, Pl_one_fst] at h
  have e1 : ∀ x : Fin 11, dot3 (c.p x) c.y = dot3 c.y (c.p x) := fun x => Thomson.StarInst7.dot3_comm _ _
  simp only [e1, Finset.sum_add_distrib] at h
  have E1 : ∑ x : Fin 11, a * (b / 11) * (Pl (dot3 c.y (c.p x)) l).1 =
      a * b * ((∑ x : Fin 11, (Pl (dot3 c.y (c.p x)) l).1) / 11) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have E2 : ∑ x : Fin 11, b / 11 * a * (Pl (dot3 c.y (c.p x)) l).1 =
      a * b * ((∑ x : Fin 11, (Pl (dot3 c.y (c.p x)) l).1) / 11) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have E3 : ∑ x : Fin 11, ∑ z : Fin 11, b / 11 * (b / 11) * (Pl (dot3 (c.p x) (c.p z)) l).1 =
      b * b * ((∑ x : Fin 11, ∑ z : Fin 11, (Pl (dot3 (c.p x) (c.p z)) l).1) / 121) := by
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_div, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  linarith [h, E1, E2, E3]

theorem add_entries (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (l wo wa wt : ℕ) (q1 q2 : ℚ) (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows 2 (.gen P) = true)
    (hP0 : (P.getD 0 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wo⟩])
    (hP1 : (P.getD 1 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wa⟩])
    (hP2 : (P.getD 1 []).getD 1 [] = [⟨q1, 0, (0, 0, 0), (0, 0, 0), wo⟩, ⟨q2, 1, (0, 0, 0), (0, 0, 0), wt⟩])
    (hq1 : (q1 : ℝ) = 1 / 11) (hq2 : (q2 : ℝ) = 10 / 11)
    (hWo : W.getD wo [] = one3) (hWa : W.getD wa [] = (legS (crd3 sc 0 0) l).1)
    (hWt : W.getD wt [] = (legS (crd3 sc 1 2) l).1) :
    rval (rowAt rows 0 0) (fun r => ext (yv sc c) (cols.getD r 0)) = 1 ∧
    rval (rowAt rows 0 1) (fun r => ext (yv sc c) (cols.getD r 0)) =
      (∑ x : Fin 11, (Pl (dot3 c.y (c.p x)) l).1) / 11 ∧
    rval (rowAt rows 1 1) (fun r => ext (yv sc c) (cols.getD r 0)) =
      (∑ x : Fin 11, ∑ z : Fin 11, (Pl (dot3 (c.p x) (c.p z)) l).1) / 121 := by
  have hS1 : c.samp 1 = c.sP := rfl
  have hS0 : c.samp 0 = c.sA := rfl
  have hA : ∀ x : Fin 11, ev3 (crd3 sc 0 0) (nx sc 0 (dot3 c.y (c.p x))) 0 0 = dot3 c.y (c.p x) :=
    fun x => ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
  have hLa : ∀ x : Fin 11, ev3 (legS (crd3 sc 0 0) l).1 (nx sc 0 (dot3 c.y (c.p x))) 0 0 =
      (Pl (dot3 c.y (c.p x)) l).1 := fun x => (ev3_legS _ _ _ _ _ (hA x) l).1
  have hLt : ∀ x z : Fin 11, ev3 (legS (crd3 sc 1 2) l).1 (nx sc 0 (dot3 c.y (c.p x)))
      (nx sc 0 (dot3 c.y (c.p z))) (nx sc 1 (dot3 (c.p x) (c.p z))) = (Pl (dot3 (c.p x) (c.p z)) l).1 :=
    fun x z => (ev3_legS _ _ _ _ _ (uvt_val sc h c x z).2.2 l).1
  have hsplit : ∀ x : Fin 11, ∑ z : Fin 11, (Pl (dot3 (c.p x) (c.p z)) l).1 =
      (∑ z : Fin 11, if z ≠ x then (Pl (dot3 (c.p x) (c.p z)) l).1 else 0) + 1 := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      if_neg (not_not.mpr rfl), zero_add, hy.unitP x, Pl_one_fst]
    rw [Finset.sum_congr rfl (fun z hz => if_pos (Finset.mem_erase.mp hz).1)]; ring
  have hm := momsem55 sc h c hy.good
  refine ⟨?_, ?_, ?_⟩
  · rw [blockOK_entry (Sx c) Ox (Cx sc c) sc.mom sc.supp _ hm W cols rows 2 _ hok (le_refl 0) (by norm_num)]
    simp only [BSpec.parts, hP0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 2 by norm_num),
      show (if (0 : ℕ) < 2 then (0 : ℕ) else 0 - 2) = 0 from rfl, crdG, if_pos (show (0 : ℕ) < 1 by norm_num), hWo]
    rw [hS0, PoleCfg.avg_sA]
    simp only [m3, cheb_zero, mul_one, ev3_one]
    norm_num
  · rw [blockOK_entry (Sx c) Ox (Cx sc c) sc.mom sc.supp _ hm W cols rows 2 _ hok (by norm_num) (by norm_num)]
    simp only [BSpec.parts, hP1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 2 by norm_num),
      show (if (0 : ℕ) < 2 then (0 : ℕ) else 0 - 2) = 0 from rfl, crdG, if_pos (show (0 : ℕ) < 1 by norm_num), hWa]
    rw [hS0, PoleCfg.avg_sA]
    simp only [m3, cheb_zero, mul_one, one_mul, hLa, Rat.cast_one]
  · rw [blockOK_entry (Sx c) Ox (Cx sc c) sc.mom sc.supp _ hm W cols rows 2 _ hok (le_refl 1) (by norm_num)]
    simp only [BSpec.parts, hP2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 2 by norm_num), if_pos (show (0 : ℕ) < 2 by norm_num),
      show (if (1 : ℕ) < 2 then (1 : ℕ) else 1 - 2) = 1 from rfl, show (if (0 : ℕ) < 2 then (0 : ℕ) else 0 - 2) = 0 from rfl,
      crdG, if_neg (show ¬ (1 : ℕ) < 1 by norm_num), if_pos (show (0 : ℕ) < 1 by norm_num), hWo, hWt]
    rw [hS1, hS0, PoleCfg.avg_sP, PoleCfg.avg_sA]
    simp only [m3, cheb_zero, mul_one, one_mul, ev3_one, hLt]
    rw [hq1, hq2, Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem add_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (l wo wa wt : ℕ) (q1 q2 : ℚ) (P : List (List (List Part)))
    (hadd : Thomson.CapHigh.nrmM (Thomson.CapHigh.addM l) = [])
    (hw : ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m)
    (hok : blockOK sc.mom sc.supp W cols rows 2 (.gen P) = true)
    (hP0 : (P.getD 0 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wo⟩])
    (hP1 : (P.getD 1 []).getD 0 [] = [⟨1, 0, (0, 0, 0), (0, 0, 0), wa⟩])
    (hP2 : (P.getD 1 []).getD 1 [] = [⟨q1, 0, (0, 0, 0), (0, 0, 0), wo⟩, ⟨q2, 1, (0, 0, 0), (0, 0, 0), wt⟩])
    (hq1 : (q1 : ℝ) = 1 / 11) (hq2 : (q2 : ℝ) = 10 / 11)
    (hWo : W.getD wo [] = one3) (hWa : W.getD wa [] = (legS (crd3 sc 0 0) l).1)
    (hWt : W.getD wt [] = (legS (crd3 sc 1 2) l).1) :
    PSDn (matOf rows cols (ext (yv sc c))) 2 := by
  intro v
  obtain ⟨e0, e1, e2⟩ := add_entries sc h c hy W cols rows l wo wa wt q1 q2 P hok hP0 hP1 hP2 hq1 hq2 hWo hWa hWt
  have key := leg_pole_sites l hadd hw c hy.unitY hy.unitP (v 0) (v 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold matOf
  simp only [le_refl, if_true, show (0 : ℕ) ≤ 1 by norm_num, show ¬ (1 : ℕ) ≤ 0 by norm_num, if_false, e0, e1, e2]
  nlinarith [key]

end Thomson.Cap55
