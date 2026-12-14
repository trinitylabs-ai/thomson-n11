import CapCeil.Cap55Main
import Deg78.Angle78
import PhysicalRootHandoff

/-! # Empty 55° cap: the covering-radius window `55 ≤ r ≤ 180` (Claude, 2026-12-12)

`HasRadius p r` gives a unit pole `y` with every height `y·p_i ≤ cos r° ≤ cos 55° ≤ 573577/10⁶` (the last step from the
`tb` cosine table of `Angle78`). With pair dots `≤ 283449/500000` (the `PhysicalRows` hypothesis), `main55` bounds the
energy below by `40598717075407/10¹²`, i.e. `energy p - comparisonU ≥ 2266567/10⁹`. -/

namespace Thomson.Cap55
open Thomson.StarInst (V3 dot3 chd)

theorem cos55_le : Real.cos (55 * Real.pi / 180) ≤ 573577 / 1000000 := by
  have h := (Thomson.AngleCert.tb_mem 55 (by norm_num)).1.2
  have hc : (((Thomson.AngleCert.tb 55).c.hi : ℤ) : ℚ) ≤ 573577 / 1000000 * (Thomson.AngleCert.SC : ℚ) := by
    decide +kernel
  have hc' : ((((Thomson.AngleCert.tb 55).c.hi : ℤ) : ℚ) : ℝ) ≤
      ((573577 / 1000000 * (Thomson.AngleCert.SC : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hc
  have hS := Thomson.AngleCert.SC_pos
  push_cast at h hc'
  nlinarith

theorem sqd_eq (a b : Fin 3 → ℝ) (ha : ∑ k : Fin 3, (a k) ^ 2 = 1) (hb : ∑ k : Fin 3, (b k) ^ 2 = 1) :
    Thomson.sqDistance a b = 2 - 2 * dot3 a b := by
  simp only [Thomson.sqDistance, dot3, Fin.sum_univ_three] at *
  linear_combination ha + hb

theorem energy_eq (p : Thomson.Configuration 11) (hs : Thomson.OnUnitSphere p) :
    Thomson.energy p = (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (p i) (p j) else 0) / 2 := by
  set g : Fin 11 → Fin 11 → ℝ := fun i j => 1 / chd (p i) (p j) with hg
  show Thomson.energy p = (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then g i j else 0) / 2
  have hgs : ∀ i j, g i j = g j i := by
    intro i j; simp only [hg, chd, Thomson.StarInst7.dot3_comm (p i) (p j)]
  have e1 : Thomson.energy p = ∑ i : Fin 11, ∑ j : Fin 11, if i < j then g i j else 0 := by
    unfold Thomson.energy
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    split_ifs
    · simp only [hg, chd, sqd_eq (p i) (p j) (hs i) (hs j)]
    · rfl
  have split : ∀ i j : Fin 11, (if j ≠ i then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos (ne_of_gt h), if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · simp
    · rw [if_pos (ne_of_lt h), if_neg (not_lt.mpr h.le), if_pos h]; ring
  have e2 : ∑ i : Fin 11, ∑ j : Fin 11, (if j < i then g i j else 0) =
      ∑ i : Fin 11, ∑ j : Fin 11, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hgs]
  simp only [split, Finset.sum_add_distrib]
  rw [e1, e2]; ring

/-- **Covering-radius row w8** (own constant `2266567/10⁹`; the archived row constant was `28421/12500000`). -/
theorem w8_row (p : Thomson.Configuration 11) (r : ℝ) (hs : Thomson.OnUnitSphere p)
    (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (h55 : (55 : ℝ) ≤ r) (h180 : r ≤ 180) :
    (2266567 / 1000000000 : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  obtain ⟨-, -, -, y, hy, hyp⟩ := hr
  have hpi := Real.pi_pos
  have hcos : Real.cos (r * Real.pi / 180) ≤ 573577 / 1000000 := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 55 * Real.pi / 180 by positivity)
      (show r * Real.pi / 180 ≤ Real.pi by nlinarith) (show 55 * Real.pi / 180 ≤ r * Real.pi / 180 by nlinarith)
    linarith [cos55_le]
  have hu : ∀ i, dot3 (p i) (p i) = 1 := by
    intro i; have := hs i; simp only [dot3, Fin.sum_univ_three] at this ⊢; nlinarith [this]
  have hy' : dot3 y y = 1 := hy
  have h := main55 ⟨y, p⟩ hy' hu
    (fun i => by have := (hyp i).trans hcos; push_cast; exact this)
    (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · have := hM j i h
        rw [Thomson.dot_comm] at this
        push_cast; exact this
      · have := hM i j h
        push_cast; exact this)
  dsimp only at h
  have hU : Thomson.DelaunayHandoff.comparisonU = 40596450508190617 / 1000000000000000 := by
    unfold Thomson.DelaunayHandoff.comparisonU; norm_num
  rw [hU, energy_eq p hs]
  linarith

end Thomson.Cap55
