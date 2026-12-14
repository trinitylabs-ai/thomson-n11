import CapCeil.Cap7Psd

/-! # Covering radius 53.25°–55° (w7), part 5: hypotheses from geometry, box bounds, objective (Claude, 2026-12-12)

`cstOK2 sc g lo hi`: chord type `g` maps dots in `[lo, hi]` affinely onto `[-1, 1]` and its chord interval
`[wc - wr, wc + wr]` contains `[√(2 - 2hi), √(2 - 2lo)]`. `hyp_of7`: unit vectors with `s = y·b ∈ [SL, SH]`, all other
heights `≤ s`, and pair dots `≤ M` give `Hyp7`. `box7`: every moment variable is bounded by `limT` or `1`.
`energy7`: `10 ν₀(BO) + 45 ν₀(OO)` is the pair energy of `b` and the ten sites. -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

def cstOK2 (sc : Scheme) (g : ℕ) (lo hi : ℚ) : Prop :=
  (sc.cst g).1 - (sc.cst g).2.1 = lo ∧ (sc.cst g).1 + (sc.cst g).2.1 = hi ∧ 0 < (sc.cst g).2.1 ∧
  0 < (sc.cst g).2.2.2 ∧ 0 ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
  ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * hi ∧
  2 - 2 * lo ≤ ((sc.cst g).2.2.1 + (sc.cst g).2.2.2) ^ 2 ∧ 0 ≤ (sc.cst g).2.2.1 + (sc.cst g).2.2.2

instance (sc : Scheme) (g : ℕ) (lo hi : ℚ) : Decidable (cstOK2 sc g lo hi) := by unfold cstOK2; infer_instance

theorem nx_abs2 (sc : Scheme) (g : ℕ) (lo hi : ℚ) (hc : cstOK2 sc g lo hi) (t : ℝ) (h1 : (lo : ℝ) ≤ t)
    (h2 : t ≤ hi) : |nx sc g t| ≤ 1 := by
  obtain ⟨e1, e2, hr, -, -, -, -, -⟩ := hc
  have e1' : ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 = lo := by exact_mod_cast e1
  have e2' : ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 = hi := by exact_mod_cast e2
  have hr' : (0 : ℝ) < (sc.cst g).2.1 := by exact_mod_cast hr
  unfold nx
  rw [abs_div, abs_of_pos hr', div_le_one hr', abs_le]
  constructor <;> linarith

theorem sh_abs2 (sc : Scheme) (g : ℕ) (lo hi : ℚ) (hc : cstOK2 sc g lo hi) (a b : V3) (h1 : (lo : ℝ) ≤ dot3 a b)
    (h2 : dot3 a b ≤ hi) : |sh sc g a b| ≤ 1 := by
  obtain ⟨-, -, -, hw, hd, hd2, hu2, hu⟩ := hc
  have hw' : (0 : ℝ) < (sc.cst g).2.2.2 := by exact_mod_cast hw
  have hd' : (0 : ℝ) ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 := by exact_mod_cast hd
  have hd2' : (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * (hi : ℝ) := by exact_mod_cast hd2
  have hu2' : 2 - 2 * (lo : ℝ) ≤ (((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2) ^ 2 := by exact_mod_cast hu2
  have hu' : (0 : ℝ) ≤ (sc.cst g).2.2.1 + (sc.cst g).2.2.2 := by exact_mod_cast hu
  have hlo : ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 ≤ chd a b := by
    unfold chd
    rw [Real.le_sqrt hd'] <;> nlinarith [sq_nonneg (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2)]
  have hhi : chd a b ≤ (sc.cst g).2.2.1 + (sc.cst g).2.2.2 := by
    unfold chd
    have e := Real.sqrt_sq hu'
    have := Real.sqrt_le_sqrt (show 2 - 2 * dot3 a b ≤ (((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2) ^ 2 by linarith)
    linarith
  unfold sh
  rw [abs_div, abs_of_pos hw', div_le_one hw', abs_le]
  constructor <;> linarith

/-- Normalised hypotheses from the geometry. -/
theorem hyp_of7 (sc : Scheme) (c : Cfg7) (SL SH M : ℚ) (h0 : cstOK2 sc 0 SL SH) (h1 : cstOK2 sc 1 (-1) SH)
    (h2 : cstOK2 sc 2 (-1) M) (h3 : cstOK2 sc 3 (-1) M) (hSH : SH < 1) (hM : M < 1)
    (hy : dot3 c.y c.y = 1) (hb : dot3 c.b c.b = 1) (ho : ∀ i, dot3 (c.o i) (c.o i) = 1)
    (hs1 : (SL : ℝ) ≤ dot3 c.y c.b) (hs2 : dot3 c.y c.b ≤ SH) (hout : ∀ i, dot3 c.y (c.o i) ≤ dot3 c.y c.b)
    (hbo : ∀ i, dot3 c.b (c.o i) ≤ M) (hoo : ∀ i j, j ≠ i → dot3 (c.o i) (c.o j) ≤ M) : Hyp7 sc c := by
  have lb := fun (u v : V3) (hu : dot3 u u = 1) (hv : dot3 v v = 1) =>
    (abs_le.mp (Thomson.Cap55.abs_dot_le' u v hu hv)).1
  have hO2 : ∀ i, dot3 c.y (c.o i) ≤ (SH : ℝ) := fun i => (hout i).trans hs2
  have hm1 : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  have hSH' : (SH : ℝ) < 1 := by exact_mod_cast hSH
  have hM' : (M : ℝ) < 1 := by exact_mod_cast hM
  refine ⟨hy, hb, ho, nx_abs2 sc 0 SL SH h0 _ hs1 hs2,
    fun i => nx_abs2 sc 1 (-1) SH h1 _ (by rw [hm1]; exact lb _ _ hy (ho i)) (hO2 i),
    fun i => nx_abs2 sc 2 (-1) M h2 _ (by rw [hm1]; exact lb _ _ hb (ho i)) (hbo i),
    fun i j hij => nx_abs2 sc 3 (-1) M h3 _ (by rw [hm1]; exact lb _ _ (ho i) (ho j)) (hoo i j hij),
    sh_abs2 sc 0 SL SH h0 _ _ hs1 hs2,
    fun i => sh_abs2 sc 1 (-1) SH h1 _ _ (by rw [hm1]; exact lb _ _ hy (ho i)) (hO2 i),
    fun i => sh_abs2 sc 2 (-1) M h2 _ _ (by rw [hm1]; exact lb _ _ hb (ho i)) (hbo i),
    fun i j hij => sh_abs2 sc 3 (-1) M h3 _ _ (by rw [hm1]; exact lb _ _ (ho i) (ho j)) (hoo i j hij),
    hout, ?_⟩
  intro g hg q hq
  interval_cases g
  · rw [mem_sB (show q ∈ c.sB from hq)]; exact lt_of_le_of_lt hs2 hSH'
  · obtain ⟨i, rfl⟩ := mem_sO (show q ∈ c.sO from hq); exact lt_of_le_of_lt (hO2 i) hSH'
  · obtain ⟨i, rfl⟩ := mem_sBO (show q ∈ c.sBO from hq); exact lt_of_le_of_lt (hbo i) hM'
  · obtain ⟨i, j, hij, rfl⟩ := mem_sOO (show q ∈ c.sOO from hq); exact lt_of_le_of_lt (hoo i j hij) hM'

theorem crd_samp (sc : Scheme) (c : Cfg7) (hy : Hyp7 sc c) (g : ℕ) (hg : g < 4) :
    ∀ q ∈ c.samp g, |(crdG sc c g q).1| ≤ 1 ∧ |(crdG sc c g q).2.1| ≤ 1 ∧ |(crdG sc c g q).2.2| ≤ 1 := by
  intro q hq
  interval_cases g
  · rw [mem_sB (show q ∈ c.sB from hq)]
    simp only [crdG, if_pos (show (0 : ℕ) < 2 by norm_num), abs_zero, zero_le_one, and_true]
    exact hy.hB
  · obtain ⟨i, rfl⟩ := mem_sO (show q ∈ c.sO from hq)
    simp only [crdG, if_pos (show (1 : ℕ) < 2 by norm_num), abs_zero, zero_le_one, and_true]
    exact hy.hO i
  · obtain ⟨i, rfl⟩ := mem_sBO (show q ∈ c.sBO from hq)
    rw [crdG2]; exact ⟨hy.hB, hy.hO i, hy.hBO i⟩
  · obtain ⟨i, j, hij, rfl⟩ := mem_sOO (show q ∈ c.sOO from hq)
    rw [crdG3]; exact ⟨hy.hO i, hy.hO j, hy.hOO i j hij⟩

theorem div4 (sc : Scheme) (j : ℕ) (hj : j < 4 * sc.BLK) : j / sc.BLK < 4 := by
  apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact hj

theorem box7 (sc : Scheme) (c : Cfg7) (hy : Hyp7 sc c) (limT : ℚ) (hlim1 : 1 ≤ limT)
    (hw : ∀ g < 4, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
      1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT) :
    ∀ j < 4 * sc.BLK, |yv sc c j| ≤ (((if j % sc.BLK ≤ sc.A then limT else 1 : ℚ)) : ℝ) := by
  intro j hj
  have hg : j / sc.BLK < 4 := div4 sc j hj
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

theorem yv_T0 (sc : Scheme) (c : Cfg7) (g : ℕ) (hg : g < 4) :
    yv sc c (g * sc.BLK) = avg (c.samp g) (fun q => 1 / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have e1 : g * sc.BLK / sc.BLK = g := Nat.mul_div_cancel _ hB
  have e2 : g * sc.BLK % sc.BLK = 0 := by simp
  unfold yv
  rw [e1, e2, if_pos hg, if_pos (Nat.zero_le _), if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
  apply avg_congr; intro q _; rw [cheb_zero]

/-- The objective list `10 · e_{2·BLK} + 45 · e_{3·BLK}`. -/
theorem obj_eval7 (sc : Scheme) (y : ℕ → ℝ) :
    Thomson.DualCert.lev ((List.range (4 * sc.BLK)).map
      (fun j => if j = 2 * sc.BLK then (10 : ℚ) else if j = 3 * sc.BLK then 45 else 0)) y 0 =
      10 * y (2 * sc.BLK) + 45 * y (3 * sc.BLK) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  rw [Thomson.DualCert.lev_eq_sum]
  simp only [List.length_map, List.length_range, zero_add]
  rw [Finset.sum_eq_add_of_mem (2 * sc.BLK) (3 * sc.BLK) (Finset.mem_range.mpr (by omega))
    (Finset.mem_range.mpr (by omega)) (by omega)]
  · rw [Thomson.StarInst7.getD_map_range _ _ _ (by omega), Thomson.StarInst7.getD_map_range _ _ _ (by omega)]
    simp only [if_pos rfl, if_neg (show 3 * sc.BLK ≠ 2 * sc.BLK by omega)]
    push_cast; ring
  · intro j hj hne
    rw [Thomson.StarInst7.getD_map_range _ _ _ (Finset.mem_range.mp hj), if_neg hne.1, if_neg hne.2]
    simp

/-- `10 avg_{BO} 1/chord + 45 avg_{OO} 1/chord` is the pair energy of `b` and the ten sites. -/
theorem energy7 (sc : Scheme) (c : Cfg7) :
    10 * yv sc c (2 * sc.BLK) + 45 * yv sc c (3 * sc.BLK) =
      ∑ m : Fin 10, 1 / chd c.b (c.o m) +
        (∑ i : Fin 10, ∑ j : Fin 10, if j ≠ i then 1 / chd (c.o i) (c.o j) else 0) / 2 := by
  rw [yv_T0 sc c 2 (by norm_num), yv_T0 sc c 3 (by norm_num), show c.samp 2 = c.sBO from rfl,
    show c.samp 3 = c.sOO from rfl, Cfg7.avg_sBO, Cfg7.avg_sOO]
  ring

end Thomson.Cap7
