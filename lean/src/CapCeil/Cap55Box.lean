import CapCeil.Cap55Psd

/-! # Empty 55° cap, part 5: hypotheses from geometry, box bounds, objective (Claude, 2026-12-12)

`hyp_of`: unit pole and sites with heights `≤ s` and pair dots `≤ M` (both `< 1`) give `Hyp` once the scheme constants
of the two chord types satisfy `cstOK` (affine maps `[-1, m] → [-1, 1]`, chord floor `d` with `d² ≤ 2 - 2m`).
`box55`: every moment variable is bounded by `limT` (chord series slots) or `1`. `yv_T0`: the first chord slot of a
type is `avg 1/chord`. -/

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

/-- Scheme constants of chord type `g` for dots in `[-1, m]`. -/
def cstOK (sc : Scheme) (g : ℕ) (m : ℚ) : Prop :=
  (sc.cst g).1 - (sc.cst g).2.1 = -1 ∧ (sc.cst g).1 + (sc.cst g).2.1 = m ∧ 0 < (sc.cst g).2.1 ∧
  (sc.cst g).2.2.1 + (sc.cst g).2.2.2 = 2 ∧ 0 < (sc.cst g).2.2.2 ∧ 0 ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
  ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * m

instance (sc : Scheme) (g : ℕ) (m : ℚ) : Decidable (cstOK sc g m) := by unfold cstOK; infer_instance

theorem abs_dot_le' (y z : V3) (hy : dot3 y y = 1) (hz : dot3 z z = 1) : |dot3 y z| ≤ 1 := by
  simp only [dot3, Fin.sum_univ_three] at *
  rw [abs_le]; constructor <;>
    nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1), sq_nonneg (y 2 - z 2),
      sq_nonneg (y 0 + z 0), sq_nonneg (y 1 + z 1), sq_nonneg (y 2 + z 2)]

theorem nx_abs (sc : Scheme) (g : ℕ) (m : ℚ) (hc : cstOK sc g m) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ m) :
    |nx sc g t| ≤ 1 := by
  obtain ⟨e1, e2, hr, -, -, -, -⟩ := hc
  have e1' : ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 = -1 := by exact_mod_cast e1
  have e2' : ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 = m := by exact_mod_cast e2
  have hr' : (0 : ℝ) < (sc.cst g).2.1 := by exact_mod_cast hr
  unfold nx
  rw [abs_div, abs_of_pos hr', div_le_one hr', abs_le]
  constructor <;> linarith

theorem sh_abs (sc : Scheme) (g : ℕ) (m : ℚ) (hc : cstOK sc g m) (a b : V3) (h1 : -1 ≤ dot3 a b)
    (h2 : dot3 a b ≤ m) : |sh sc g a b| ≤ 1 := by
  obtain ⟨-, -, -, e3, hw, hd, hd2⟩ := hc
  have e3' : ((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2 = 2 := by exact_mod_cast e3
  have hw' : (0 : ℝ) < (sc.cst g).2.2.2 := by exact_mod_cast hw
  have hd' : (0 : ℝ) ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 := by exact_mod_cast hd
  have hd2' : (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * (m : ℝ) := by exact_mod_cast hd2
  have hlo : ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 ≤ chd a b := by
    unfold chd
    rw [Real.le_sqrt hd'] <;> nlinarith [sq_nonneg (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2)]
  have hhi : chd a b ≤ 2 := by
    unfold chd
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have := Real.sqrt_le_sqrt (show 2 - 2 * dot3 a b ≤ 4 by linarith)
    linarith
  unfold sh
  rw [abs_div, abs_of_pos hw', div_le_one hw', abs_le]
  constructor <;> linarith

/-- Normalised hypotheses from the geometry. -/
theorem hyp_of (sc : Scheme) (c : PoleCfg) (s M : ℚ) (h0 : cstOK sc 0 s) (h1 : cstOK sc 1 M)
    (hs1 : s < 1) (hM1 : M < 1) (hy : dot3 c.y c.y = 1) (hp : ∀ i, dot3 (c.p i) (c.p i) = 1)
    (hh : ∀ i, dot3 c.y (c.p i) ≤ s) (ht : ∀ i j, j ≠ i → dot3 (c.p i) (c.p j) ≤ M) : Hyp sc c where
  unitY := hy
  unitP := hp
  hts := fun i => nx_abs sc 0 s h0 _ (abs_le.mp (abs_dot_le' _ _ hy (hp i))).1 (hh i)
  dts := fun i j hij => nx_abs sc 1 M h1 _ (abs_le.mp (abs_dot_le' _ _ (hp i) (hp j))).1 (ht i j hij)
  shA := fun i => sh_abs sc 0 s h0 _ _ (abs_le.mp (abs_dot_le' _ _ hy (hp i))).1 (hh i)
  shP := fun i j hij => sh_abs sc 1 M h1 _ _ (abs_le.mp (abs_dot_le' _ _ (hp i) (hp j))).1 (ht i j hij)
  good := by
    intro g hg q hq
    have hs' : (s : ℝ) < 1 := by exact_mod_cast hs1
    have hM' : (M : ℝ) < 1 := by exact_mod_cast hM1
    interval_cases g
    · obtain ⟨i, rfl⟩ := mem_sA hq; exact lt_of_le_of_lt (hh i) hs'
    · obtain ⟨i, j, hij, rfl⟩ := mem_sP hq; exact lt_of_le_of_lt (ht i j hij) hM'

theorem crd_samp (sc : Scheme) (c : PoleCfg) (hy : Hyp sc c) (g : ℕ) (hg : g < 2) :
    ∀ q ∈ c.samp g, |(crdG sc c g q).1| ≤ 1 ∧ |(crdG sc c g q).2.1| ≤ 1 ∧ |(crdG sc c g q).2.2| ≤ 1 := by
  intro q hq
  interval_cases g
  · obtain ⟨i, rfl⟩ := mem_sA hq
    simp only [crdG, if_pos (show (0 : ℕ) < 1 by norm_num), abs_zero, zero_le_one, and_true]
    exact hy.hts i
  · obtain ⟨i, j, hij, rfl⟩ := mem_sP hq
    simp only [crdG, if_neg (show ¬ (1 : ℕ) < 1 by norm_num)]
    exact ⟨hy.hts i, hy.hts j, hy.dts i j hij⟩

theorem div2 (sc : Scheme) (j : ℕ) (hj : j < 2 * sc.BLK) : j / sc.BLK < 2 := by
  apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact hj

theorem box55 (sc : Scheme) (c : PoleCfg) (hy : Hyp sc c) (limT : ℚ) (hlim1 : 1 ≤ limT)
    (hw : ∀ g < 2, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
      1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT) :
    ∀ j < 2 * sc.BLK, |yv sc c j| ≤ (((if j % sc.BLK ≤ sc.A then limT else 1 : ℚ)) : ℝ) := by
  intro j hj
  have hg : j / sc.BLK < 2 := div2 sc j hj
  have hT1 : (1 : ℝ) ≤ limT := by exact_mod_cast hlim1
  unfold yv
  rw [if_pos hg]
  by_cases hA : j % sc.BLK ≤ sc.A
  · simp only [if_pos hA]
    by_cases h1 : j % sc.BLK = 1
    · simp only [if_pos h1, abs_zero]; linarith
    · simp only [if_neg h1]
      apply Thomson.StarInst7.abs_avg_le _ (c.samp_ne_nil _)
      intro q hq
      obtain ⟨hw0, hd, hT⟩ := hw _ hg
      have hsq := abs_le.mp (sh_samp sc c hy _ hg q hq)
      have hpos := chd_pos q.1 q.2 (hy.good _ hg q hq)
      have e := sh_chd sc (j / sc.BLK) (ne_of_gt hw0) q.1 q.2
      have hw0' : (0 : ℝ) < (sc.cst (j / sc.BLK)).2.2.2 := by exact_mod_cast hw0
      have hd' : (0 : ℝ) < ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 := by
        have : ((0 : ℚ) : ℝ) < (((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2 : ℚ) : ℝ) := by
          exact_mod_cast hd
        push_cast at this; exact this
      have hchd : ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 ≤ chd q.1 q.2 := by
        nlinarith [mul_nonneg hw0'.le (show (0 : ℝ) ≤ sh sc (j / sc.BLK) q.1 q.2 + 1 by linarith [hsq.1])]
      have hT' : (1 : ℝ) / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) ≤ limT := by
        have : (((1 / ((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2) : ℚ)) : ℝ) ≤ ((limT : ℚ) : ℝ) := by
          exact_mod_cast hT
        push_cast at this; exact this
      rw [abs_div, abs_of_pos hpos]
      have hc := cheb_abs_le _ (sh_samp sc c hy _ hg q hq) (j % sc.BLK)
      calc |cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2)| / chd q.1 q.2 ≤ 1 / chd q.1 q.2 := by
            rw [div_le_div_iff_of_pos_right hpos]; exact hc
        _ ≤ 1 / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) :=
            one_div_le_one_div_of_le hd' hchd
        _ ≤ limT := hT'
  · simp only [if_neg hA]
    push_cast
    apply Thomson.StarInst7.abs_avg_le _ (c.samp_ne_nil _)
    intro q hq
    obtain ⟨a, b, c'⟩ := crd_samp sc c hy _ hg q hq
    exact Thomson.StarInst7.m3_abs_le _ _ _ _ a b c'

theorem yv_T0 (sc : Scheme) (c : PoleCfg) (g : ℕ) (hg : g < 2) :
    yv sc c (g * sc.BLK) = avg (c.samp g) (fun q => 1 / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have e1 : g * sc.BLK / sc.BLK = g := Nat.mul_div_cancel _ hB
  have e2 : g * sc.BLK % sc.BLK = 0 := by simp
  unfold yv
  rw [e1, e2, if_pos hg, if_pos (Nat.zero_le _), if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
  apply avg_congr; intro q _; rw [cheb_zero]

/-- The objective list `55 · e_BLK`. -/
theorem obj_eval55 (sc : Scheme) (y : ℕ → ℝ) :
    Thomson.DualCert.lev ((List.range (2 * sc.BLK)).map (fun j => if j = sc.BLK then (55 : ℚ) else 0)) y 0 =
      55 * y sc.BLK := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  rw [Thomson.DualCert.lev_eq_sum]
  simp only [List.length_map, List.length_range, zero_add]
  rw [Finset.sum_eq_single sc.BLK]
  · rw [Thomson.StarInst7.getD_map_range _ _ _ (by omega)]; simp
  · intro j hj hne
    rw [Thomson.StarInst7.getD_map_range _ _ _ (Finset.mem_range.mp hj)]; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `55 · avg_pairs 1/chord` is the pair energy of the eleven sites. -/
theorem energy55 (sc : Scheme) (c : PoleCfg) :
    55 * yv sc c (1 * sc.BLK) =
      (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (c.p i) (c.p j) else 0) / 2 := by
  rw [yv_T0 sc c 1 (by norm_num), show c.samp 1 = c.sP from rfl, PoleCfg.avg_sP]
  ring

end Thomson.Cap55
