import CapCeil.Cap7Main
import CapCeil.Cap55Win

/-! # Covering radius 53.25°–55° (w7): the window row (Claude, 2026-12-12)

From `HasRadius p r`: the pole `y` has every height `≤ cos r°` and some site `p i₀` reaches it, so `s = y·p i₀ = cos r°`
with `cos 55° ≤ s ≤ cos 53.25°`; the other ten sites (`i₀.succAbove`) have heights `≤ s`. `main7` bounds the energy. -/

namespace Thomson.Cap7
open Thomson.StarInst (V3 dot3 chd)
open Finset
set_option maxHeartbeats 0

theorem cos55_ge : (22943 / 40000 : ℝ) ≤ Real.cos (55 * Real.pi / 180) := by
  have h := (Thomson.AngleCert.tb_mem 55 (by norm_num)).1.1
  have hc : (22943 / 40000 : ℚ) * (Thomson.AngleCert.SC : ℚ) ≤ (((Thomson.AngleCert.tb 55).c.lo : ℤ) : ℚ) := by
    decide +kernel
  have hc' : (((22943 / 40000 : ℚ) * (Thomson.AngleCert.SC : ℚ) : ℚ) : ℝ) ≤
      ((((Thomson.AngleCert.tb 55).c.lo : ℤ) : ℚ) : ℝ) := by exact_mod_cast hc
  have hS := Thomson.AngleCert.SC_pos
  push_cast at h hc'
  nlinarith

theorem cos5325_le : Real.cos (213 / 4 * Real.pi / 180) ≤ 299163 / 500000 := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  set d := Real.pi / 720 with hd
  have e : Real.cos (213 / 4 * Real.pi / 180) = Real.cos (53 * Real.pi / 180) * Real.cos d -
      Real.sin (53 * Real.pi / 180) * Real.sin d := by
    rw [← Real.cos_add]; congr 1; rw [hd]; ring
  have hm := Thomson.AngleCert.tb_mem 53 (by norm_num)
  have hc := hm.1.2
  have hs := hm.2.1
  have hS := Thomson.AngleCert.SC_pos
  push_cast at hc hs
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have hdl : (3141592 / 1000000 / 720 : ℝ) ≤ d := by rw [hd]; linarith
  have hdh : d ≤ (3141593 / 1000000 / 720 : ℝ) := by rw [hd]; linarith
  have hcb := Real.cos_bound (show |d| ≤ 1 by rw [abs_of_pos hd0]; exact hd1)
  rw [abs_of_pos hd0] at hcb
  have hcd : Real.cos d ≤ 1 - d ^ 2 / 2 + d ^ 4 * (5 / 96) := by linarith [(abs_le.mp hcb).2]
  have hcd0 : 0 ≤ Real.cos d := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  have hsd : d - d ^ 3 / 4 < Real.sin d := Real.sin_gt_sub_cube hd0 hd1
  -- rational envelopes
  have hd2 : (3141592 / 1000000 / 720 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hdl 2
  have hd4 : d ^ 4 ≤ (3141593 / 1000000 / 720 : ℝ) ^ 4 := pow_le_pow_left₀ hd0.le hdh 4
  have hd3 : d ^ 3 ≤ (3141593 / 1000000 / 720 : ℝ) ^ 3 := pow_le_pow_left₀ hd0.le hdh 3
  set CD : ℝ := 1 - (3141592 / 1000000 / 720 : ℝ) ^ 2 / 2 + (3141593 / 1000000 / 720 : ℝ) ^ 4 * (5 / 96) with hCD
  set SD : ℝ := (3141592 / 1000000 / 720 : ℝ) - (3141593 / 1000000 / 720 : ℝ) ^ 3 / 4 with hSD
  have hcd' : Real.cos d ≤ CD := by rw [hCD]; linarith
  have hsd' : SD ≤ Real.sin d := by rw [hSD]; linarith
  have hSD0 : 0 ≤ SD := by rw [hSD]; norm_num
  set chi : ℝ := ((Thomson.AngleCert.tb 53).c.hi : ℝ) with hchi
  set slo : ℝ := ((Thomson.AngleCert.tb 53).s.lo : ℝ) with hslo
  set S : ℝ := (Thomson.AngleCert.SC : ℝ) with hSdef
  have key : (((Thomson.AngleCert.tb 53).c.hi : ℤ) : ℚ) * (1 - (3141592 / 1000000 / 720 : ℚ) ^ 2 / 2 +
      (3141593 / 1000000 / 720 : ℚ) ^ 4 * (5 / 96)) - (((Thomson.AngleCert.tb 53).s.lo : ℤ) : ℚ) *
      ((3141592 / 1000000 / 720 : ℚ) - (3141593 / 1000000 / 720 : ℚ) ^ 3 / 4) ≤
      299163 / 500000 * (Thomson.AngleCert.SC : ℚ) := by decide +kernel
  have key' : chi * CD - slo * SD ≤ 299163 / 500000 * S := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr key
    push_cast at hcast
    rw [hchi, hslo, hSdef, hCD, hSD]; linarith
  -- cos 53° · S ≤ chi, slo ≤ sin 53° · S
  have hslo0 : 0 ≤ slo := by
    have : (0 : ℚ) ≤ (((Thomson.AngleCert.tb 53).s.lo : ℤ) : ℚ) := by decide +kernel
    have : (0 : ℝ) ≤ (((Thomson.AngleCert.tb 53).s.lo : ℤ) : ℝ) := by exact_mod_cast this
    rw [hslo]; exact this
  have hc53 : Real.cos (53 * Real.pi / 180) * S ≤ chi := by rw [hSdef, hchi]; exact hc
  have hs53 : slo ≤ Real.sin (53 * Real.pi / 180) * S := by rw [hSdef, hslo]; exact hs
  have hSpos : 0 < S := by rw [hSdef]; exact hS
  rw [e]
  have h1 : Real.cos (53 * Real.pi / 180) * Real.cos d * S ≤ chi * CD := by
    have hc530 : 0 ≤ chi := by
      have hcos53 : 0 ≤ Real.cos (53 * Real.pi / 180) := by
        apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
      exact le_trans (mul_nonneg hcos53 hSpos.le) hc53
    calc Real.cos (53 * Real.pi / 180) * Real.cos d * S = (Real.cos (53 * Real.pi / 180) * S) * Real.cos d := by ring
      _ ≤ chi * Real.cos d := mul_le_mul_of_nonneg_right hc53 hcd0
      _ ≤ chi * CD := mul_le_mul_of_nonneg_left hcd' hc530
  have h2 : slo * SD ≤ Real.sin (53 * Real.pi / 180) * Real.sin d * S := by
    calc slo * SD ≤ (Real.sin (53 * Real.pi / 180) * S) * SD := mul_le_mul_of_nonneg_right hs53 hSD0
      _ ≤ (Real.sin (53 * Real.pi / 180) * S) * Real.sin d :=
          mul_le_mul_of_nonneg_left hsd' (le_trans hslo0 hs53)
      _ = Real.sin (53 * Real.pi / 180) * Real.sin d * S := by ring
  have h3 : (Real.cos (53 * Real.pi / 180) * Real.cos d - Real.sin (53 * Real.pi / 180) * Real.sin d) * S ≤
      299163 / 500000 * S := by linarith only [h1, h2, key']
  exact le_of_mul_le_mul_right h3 hSpos

/-- Energy split at the marked site `i₀`. -/
theorem energy_split (p : Thomson.Configuration 11) (i0 : Fin 11) :
    (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (p i) (p j) else 0) / 2 =
      ∑ m : Fin 10, 1 / chd (p i0) (p (i0.succAbove m)) +
        (∑ i : Fin 10, ∑ j : Fin 10, if j ≠ i then 1 / chd (p (i0.succAbove i)) (p (i0.succAbove j)) else 0) / 2 := by
  set g : Fin 11 → Fin 11 → ℝ := fun i j => 1 / chd (p i) (p j) with hg
  have hgs : ∀ i j, g i j = g j i := by
    intro i j; simp only [hg, chd, Thomson.StarInst7.dot3_comm (p i) (p j)]
  show (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then g i j else 0) / 2 =
    ∑ m : Fin 10, g i0 (i0.succAbove m) +
      (∑ i : Fin 10, ∑ j : Fin 10, if j ≠ i then g (i0.succAbove i) (i0.succAbove j) else 0) / 2
  have inner0 : ∑ j : Fin 11, (if j ≠ i0 then g i0 j else 0) = ∑ m : Fin 10, g i0 (i0.succAbove m) := by
    rw [Fin.sum_univ_succAbove _ i0, if_neg (not_not.mpr rfl), zero_add]
    apply Finset.sum_congr rfl; intro m _; rw [if_pos (Fin.succAbove_ne i0 m)]
  have inner1 : ∀ m : Fin 10, ∑ j : Fin 11, (if j ≠ i0.succAbove m then g (i0.succAbove m) j else 0) =
      g i0 (i0.succAbove m) + ∑ m' : Fin 10, (if m' ≠ m then g (i0.succAbove m) (i0.succAbove m') else 0) := by
    intro m
    rw [Fin.sum_univ_succAbove _ i0, if_pos (Ne.symm (Fin.succAbove_ne i0 m)), hgs]
    congr 1
    apply Finset.sum_congr rfl; intro m' _
    by_cases hmm : m' = m
    · subst hmm; simp
    · rw [if_pos (fun h => hmm ((Fin.succAbove_right_inj).mp h)), if_pos hmm]
  rw [Fin.sum_univ_succAbove _ i0, inner0]
  simp only [inner1, Finset.sum_add_distrib]
  ring

/-- **Covering-radius row w7** (own constant `1362696/10⁹`; the archived row constant was `83431/50000000`). -/
theorem w7_row (p : Thomson.Configuration 11) (r : ℝ) (hs : Thomson.OnUnitSphere p)
    (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (h1 : (213 / 4 : ℝ) ≤ r) (h2 : r ≤ 55) :
    (1362696 / 1000000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  obtain ⟨-, -, hall, y, hy, hyp⟩ := hr
  obtain ⟨i0, hi0⟩ := hall y hy
  have hpi := Real.pi_pos
  have hcl : Real.cos (55 * Real.pi / 180) ≤ Real.cos (r * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hch : Real.cos (r * Real.pi / 180) ≤ Real.cos (213 / 4 * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hsv : Thomson.dot y (p i0) = Real.cos (r * Real.pi / 180) := le_antisymm (hyp i0) hi0
  have hu : ∀ i, dot3 (p i) (p i) = 1 := by
    intro i; have := hs i; simp only [dot3, Fin.sum_univ_three] at this ⊢; nlinarith [this]
  have hy' : dot3 y y = 1 := hy
  have hdc : ∀ i j : Fin 11, i ≠ j → dot3 (p i) (p j) ≤ (283449 / 500000 : ℝ) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hM i j h
    · have := hM j i h; rw [Thomson.dot_comm] at this; exact this
  have h := main7 ⟨y, p i0, fun m => p (i0.succAbove m)⟩ hy' (hu i0) (fun m => hu _)
    (by have := cos55_ge; push_cast; show _ ≤ Thomson.dot y (p i0); rw [hsv]; linarith)
    (by have := cos5325_le; push_cast; show Thomson.dot y (p i0) ≤ _; rw [hsv]; linarith)
    (fun m => by show Thomson.dot y (p _) ≤ Thomson.dot y (p i0); rw [hsv]; exact hyp _)
    (fun m => by push_cast; exact hdc _ _ (Ne.symm (Fin.succAbove_ne i0 m)))
    (fun i j hij => by push_cast; exact hdc _ _ (fun h => hij ((Fin.succAbove_right_inj).mp h).symm))
  dsimp only at h
  have hU : Thomson.DelaunayHandoff.comparisonU = 40596450508190617 / 1000000000000000 := by
    unfold Thomson.DelaunayHandoff.comparisonU; norm_num
  rw [hU, Thomson.Cap55.energy_eq p hs, energy_split p i0]
  linarith

end Thomson.Cap7
