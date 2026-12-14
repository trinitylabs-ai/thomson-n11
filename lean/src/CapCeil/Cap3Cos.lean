import Deg78.Angle78

/-! # Outward rational cosine bounds for covering-radius windows `w6..w0` (`51.50°–53.25°`)

100% pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axiom`), using `Thomson.AngleCert.tb_mem`
and fourth/third-order Taylor bounds on `[0, 1°]`.
-/

namespace Thomson.Cap3

abbrev cosHiOK (deg num den : ℕ) (qhi : ℚ) : Prop :=
  let dlo : ℚ := (num : ℚ) * (3141592 / 1000000) / ((den : ℚ) * 180)
  let dhi : ℚ := (num : ℚ) * (3141593 / 1000000) / ((den : ℚ) * 180)
  let CD : ℚ := 1 - dlo ^ 2 / 2 + dhi ^ 4 * (5 / 96)
  let SD : ℚ := dlo - dhi ^ 3 / 4
  ((((deg ≤ 90 ∧ 0 < den) ∧ num ≤ den) ∧ 0 ≤ SD) ∧
    0 ≤ (((Thomson.AngleCert.tb deg).s.lo : ℤ) : ℚ)) ∧
    (((Thomson.AngleCert.tb deg).c.hi : ℤ) : ℚ) * CD -
      (((Thomson.AngleCert.tb deg).s.lo : ℤ) : ℚ) * SD ≤ qhi * (Thomson.AngleCert.SC : ℚ)

abbrev cosLoOK (deg num den : ℕ) (qlo : ℚ) : Prop :=
  let dhi : ℚ := (num : ℚ) * (3141593 / 1000000) / ((den : ℚ) * 180)
  let CD : ℚ := 1 - dhi ^ 2 / 2 - dhi ^ 4 * (5 / 96)
  let SD : ℚ := dhi
  (((((deg ≤ 90 ∧ 0 < den) ∧ num ≤ den) ∧ 0 ≤ CD) ∧
    0 ≤ (((Thomson.AngleCert.tb deg).c.lo : ℤ) : ℚ)) ∧
    0 ≤ (((Thomson.AngleCert.tb deg).s.hi : ℤ) : ℚ)) ∧
    qlo * (Thomson.AngleCert.SC : ℚ) ≤
      (((Thomson.AngleCert.tb deg).c.lo : ℤ) : ℚ) * CD -
        (((Thomson.AngleCert.tb deg).s.hi : ℤ) : ℚ) * SD

theorem cos_hi_sound (deg num den : ℕ) (r : ℚ) (qhi : ℚ)
    (hr : r = (deg : ℚ) + (num : ℚ) / (den : ℚ))
    (hok : cosHiOK deg num den qhi) :
    Real.cos ((r : ℝ) * Real.pi / 180) ≤ qhi := by
  obtain ⟨⟨⟨⟨⟨hdeg, hden⟩, hnd⟩, hSD0⟩, hslo0⟩, hkey⟩ := hok
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hndR : (num : ℝ) ≤ den := by exact_mod_cast hnd
  set d := (num : ℝ) * Real.pi / ((den : ℝ) * 180) with hd
  have e : Real.cos ((r : ℝ) * Real.pi / 180) =
      Real.cos ((deg : ℝ) * Real.pi / 180) * Real.cos d -
      Real.sin ((deg : ℝ) * Real.pi / 180) * Real.sin d := by
    rw [hr]; push_cast
    rw [← Real.cos_add]; congr 1; rw [hd]; field_simp
  have hm := Thomson.AngleCert.tb_mem deg (by omega)
  have hc := hm.1.2
  have hs := hm.2.1
  have hS := Thomson.AngleCert.SC_pos
  push_cast at hc hs
  set dlo : ℚ := (num : ℚ) * (3141592 / 1000000) / ((den : ℚ) * 180)
  set dhi : ℚ := (num : ℚ) * (3141593 / 1000000) / ((den : ℚ) * 180)
  have hd_nn : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by
    rw [hd, div_le_one (by positivity)]
    have : (num : ℝ) * Real.pi ≤ (den : ℝ) * 4 := by nlinarith
    linarith
  have hdlo_nn : (0 : ℝ) ≤ (dlo : ℝ) := by positivity
  have hpi1' : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [hpi1]
  have hpi2' : Real.pi ≤ (3141593 / 1000000 : ℝ) := by linarith [hpi2]
  have hdl : (dlo : ℝ) ≤ d := by
    dsimp only [dlo]; push_cast; rw [hd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi1' (Nat.cast_nonneg _)) (by positivity)
  have hdh : d ≤ (dhi : ℝ) := by
    dsimp only [dhi]; push_cast; rw [hd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi2' (Nat.cast_nonneg _)) (by positivity)
  have hcb := Real.cos_bound (show |d| ≤ 1 by rw [abs_of_nonneg hd_nn]; exact hd1)
  rw [abs_of_nonneg hd_nn] at hcb
  have hcd : Real.cos d ≤ 1 - d ^ 2 / 2 + d ^ 4 * (5 / 96) := by linarith [(abs_le.mp hcb).2]
  have hcd0 : 0 ≤ Real.cos d := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  have hsd : d - d ^ 3 / 4 ≤ Real.sin d := by
    by_cases hnum : num = 0
    · subst hnum; simp [hd]
    · have hd0 : 0 < d := by
        have : (0 : ℝ) < num := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnum)
        rw [hd]; positivity
      exact (Real.sin_gt_sub_cube hd0 hd1).le
  have hd2 : (dlo : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hdlo_nn hdl 2
  have hd4 : d ^ 4 ≤ (dhi : ℝ) ^ 4 := pow_le_pow_left₀ hd_nn hdh 4
  have hd3 : d ^ 3 ≤ (dhi : ℝ) ^ 3 := pow_le_pow_left₀ hd_nn hdh 3
  set CD : ℝ := 1 - (dlo : ℝ) ^ 2 / 2 + (dhi : ℝ) ^ 4 * (5 / 96)
  set SD : ℝ := (dlo : ℝ) - (dhi : ℝ) ^ 3 / 4
  have hcd' : Real.cos d ≤ CD := by dsimp only [CD]; linarith
  have hsd' : SD ≤ Real.sin d := by dsimp only [SD]; linarith
  have hSD0' : 0 ≤ SD := by
    have := (Rat.cast_le (K := ℝ)).mpr hSD0; push_cast at this; simpa [SD] using this
  have hslo0' : (0 : ℝ) ≤ ((Thomson.AngleCert.tb deg).s.lo : ℝ) := by exact_mod_cast hslo0
  have key' : ((Thomson.AngleCert.tb deg).c.hi : ℝ) * CD -
      ((Thomson.AngleCert.tb deg).s.lo : ℝ) * SD ≤ (qhi : ℝ) * (Thomson.AngleCert.SC : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hkey; push_cast at this; simpa [CD, SD] using this
  have hc0 : 0 ≤ ((Thomson.AngleCert.tb deg).c.hi : ℝ) := by
    have hcos : 0 ≤ Real.cos ((deg : ℝ) * Real.pi / 180) := by
      have hdegR : (deg : ℝ) ≤ 90 := by exact_mod_cast hdeg
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
    exact le_trans (mul_nonneg hcos hS.le) hc
  have h1 : Real.cos ((deg : ℝ) * Real.pi / 180) * Real.cos d * (Thomson.AngleCert.SC : ℝ) ≤
      ((Thomson.AngleCert.tb deg).c.hi : ℝ) * CD := by
    calc Real.cos ((deg : ℝ) * Real.pi / 180) * Real.cos d * (Thomson.AngleCert.SC : ℝ) =
          (Real.cos ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * Real.cos d := by ring
      _ ≤ ((Thomson.AngleCert.tb deg).c.hi : ℝ) * Real.cos d := mul_le_mul_of_nonneg_right hc hcd0
      _ ≤ ((Thomson.AngleCert.tb deg).c.hi : ℝ) * CD := mul_le_mul_of_nonneg_left hcd' hc0
  have h2 : ((Thomson.AngleCert.tb deg).s.lo : ℝ) * SD ≤
      Real.sin ((deg : ℝ) * Real.pi / 180) * Real.sin d * (Thomson.AngleCert.SC : ℝ) := by
    calc ((Thomson.AngleCert.tb deg).s.lo : ℝ) * SD ≤
          (Real.sin ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * SD :=
          mul_le_mul_of_nonneg_right hs hSD0'
      _ ≤ (Real.sin ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * Real.sin d :=
          mul_le_mul_of_nonneg_left hsd' (le_trans hslo0' hs)
      _ = _ := by ring
  rw [e]
  exact le_of_mul_le_mul_right (by linarith only [h1, h2, key']) hS

theorem cos_lo_sound (deg num den : ℕ) (r : ℚ) (qlo : ℚ)
    (hr : r = (deg : ℚ) + (num : ℚ) / (den : ℚ))
    (hok : cosLoOK deg num den qlo) :
    (qlo : ℝ) ≤ Real.cos ((r : ℝ) * Real.pi / 180) := by
  obtain ⟨⟨⟨⟨⟨⟨hdeg, hden⟩, hnd⟩, hCD0⟩, hclo0⟩, hshi0⟩, hkey⟩ := hok
  have hpi2 := Real.pi_lt_d6
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hndR : (num : ℝ) ≤ den := by exact_mod_cast hnd
  set d := (num : ℝ) * Real.pi / ((den : ℝ) * 180) with hd
  have e : Real.cos ((r : ℝ) * Real.pi / 180) =
      Real.cos ((deg : ℝ) * Real.pi / 180) * Real.cos d -
      Real.sin ((deg : ℝ) * Real.pi / 180) * Real.sin d := by
    rw [hr]; push_cast
    rw [← Real.cos_add]; congr 1; rw [hd]; field_simp
  have hm := Thomson.AngleCert.tb_mem deg (by omega)
  have hc := hm.1.1
  have hs := hm.2.2
  have hS := Thomson.AngleCert.SC_pos
  push_cast at hc hs
  set dhi : ℚ := (num : ℚ) * (3141593 / 1000000) / ((den : ℚ) * 180)
  have hd_nn : 0 ≤ d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by
    rw [hd, div_le_one (by positivity)]
    have : (num : ℝ) * Real.pi ≤ (den : ℝ) * 4 := by nlinarith [Real.pi_pos]
    linarith
  have hpi2' : Real.pi ≤ (3141593 / 1000000 : ℝ) := by linarith [hpi2]
  have hdh : d ≤ (dhi : ℝ) := by
    dsimp only [dhi]; push_cast; rw [hd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi2' (Nat.cast_nonneg _)) (by positivity)
  have hcb := Real.cos_bound (show |d| ≤ 1 by rw [abs_of_nonneg hd_nn]; exact hd1)
  rw [abs_of_nonneg hd_nn] at hcb
  have hcd : 1 - d ^ 2 / 2 - d ^ 4 * (5 / 96) ≤ Real.cos d := by linarith [(abs_le.mp hcb).1]
  have hsd : Real.sin d ≤ d := Real.sin_le hd_nn
  have hsd0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_nn (by linarith [Real.pi_gt_d6])
  have hd2 : d ^ 2 ≤ (dhi : ℝ) ^ 2 := pow_le_pow_left₀ hd_nn hdh 2
  have hd4 : d ^ 4 ≤ (dhi : ℝ) ^ 4 := pow_le_pow_left₀ hd_nn hdh 4
  set CD : ℝ := 1 - (dhi : ℝ) ^ 2 / 2 - (dhi : ℝ) ^ 4 * (5 / 96)
  set SD : ℝ := (dhi : ℝ)
  have hcd' : CD ≤ Real.cos d := by dsimp only [CD]; linarith
  have hsd' : Real.sin d ≤ SD := by dsimp only [SD]; linarith
  have hCD0' : 0 ≤ CD := by
    have := (Rat.cast_le (K := ℝ)).mpr hCD0; push_cast at this; simpa [CD] using this
  have hclo0' : (0 : ℝ) ≤ ((Thomson.AngleCert.tb deg).c.lo : ℝ) := by exact_mod_cast hclo0
  have hshi0' : (0 : ℝ) ≤ ((Thomson.AngleCert.tb deg).s.hi : ℝ) := by exact_mod_cast hshi0
  have key' : (qlo : ℝ) * (Thomson.AngleCert.SC : ℝ) ≤
      ((Thomson.AngleCert.tb deg).c.lo : ℝ) * CD - ((Thomson.AngleCert.tb deg).s.hi : ℝ) * SD := by
    have := (Rat.cast_le (K := ℝ)).mpr hkey; push_cast at this; simpa [CD, SD] using this
  have h1 : ((Thomson.AngleCert.tb deg).c.lo : ℝ) * CD ≤
      Real.cos ((deg : ℝ) * Real.pi / 180) * Real.cos d * (Thomson.AngleCert.SC : ℝ) := by
    calc ((Thomson.AngleCert.tb deg).c.lo : ℝ) * CD ≤
          (Real.cos ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * CD :=
          mul_le_mul_of_nonneg_right hc hCD0'
      _ ≤ (Real.cos ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * Real.cos d :=
          mul_le_mul_of_nonneg_left hcd' (le_trans hclo0' hc)
      _ = _ := by ring
  have h2 : Real.sin ((deg : ℝ) * Real.pi / 180) * Real.sin d * (Thomson.AngleCert.SC : ℝ) ≤
      ((Thomson.AngleCert.tb deg).s.hi : ℝ) * SD := by
    calc Real.sin ((deg : ℝ) * Real.pi / 180) * Real.sin d * (Thomson.AngleCert.SC : ℝ) =
          (Real.sin ((deg : ℝ) * Real.pi / 180) * (Thomson.AngleCert.SC : ℝ)) * Real.sin d := by ring
      _ ≤ ((Thomson.AngleCert.tb deg).s.hi : ℝ) * Real.sin d := mul_le_mul_of_nonneg_right hs hsd0
      _ ≤ ((Thomson.AngleCert.tb deg).s.hi : ℝ) * SD := mul_le_mul_of_nonneg_left hsd' hshi0'
  rw [e]
  exact le_of_mul_le_mul_right (by linarith only [h1, h2, key']) hS

/-! ## Concrete window endpoint cosine bounds (`51.50°` through `53.25°`) -/

private theorem tb51_eq : Thomson.AngleCert.tb 51 =
    ⟨⟨11608901839840541820, 11608918153941724695⟩, ⟨14335803501299107683, 14335818217426332190⟩⟩ := rfl

private theorem tb52_eq : Thomson.AngleCert.tb 52 =
    ⟨⟨11356939692584171502, 11356955430351379014⟩, ⟨14536223844197208321, 14536237973022599971⟩⟩ := rfl

private theorem tb53_eq : Thomson.AngleCert.tb 53 =
    ⟨⟨11101518102704652061, 11101533273605974545⟩, ⟨14732216306392877116, 14732229859696611293⟩⟩ := rfl

theorem cos5325_ge : (149581 / 250000 : ℝ) ≤ Real.cos ((213 / 4 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 53 1 4 (213 / 4) (149581 / 250000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb53_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5300_le : Real.cos ((53 : ℝ) * Real.pi / 180) ≤ (3009077 / 5000000 : ℝ) := by
  simpa using cos_hi_sound 53 0 1 53 (3009077 / 5000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb53_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5300_ge : (1203629 / 2000000 : ℝ) ≤ Real.cos ((53 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 53 0 1 53 (1203629 / 2000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb53_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5275_le : Real.cos ((211 / 4 : ℝ) * Real.pi / 180) ≤ (1210589 / 2000000 : ℝ) := by
  simpa using cos_hi_sound 52 3 4 (211 / 4) (1210589 / 2000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5275_ge : (6052931 / 10000000 : ℝ) ≤ Real.cos ((211 / 4 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 52 3 4 (211 / 4) (6052931 / 10000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5250_le : Real.cos ((105 / 2 : ℝ) * Real.pi / 180) ≤ (3043809 / 5000000 : ℝ) := by
  simpa using cos_hi_sound 52 1 2 (105 / 2) (3043809 / 5000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5250_ge : (6087607 / 10000000 : ℝ) ≤ Real.cos ((105 / 2 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 52 1 2 (105 / 2) (6087607 / 10000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5225_le : Real.cos ((209 / 4 : ℝ) * Real.pi / 180) ≤ (6122177 / 10000000 : ℝ) := by
  simpa using cos_hi_sound 52 1 4 (209 / 4) (6122177 / 10000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5225_ge : (6122167 / 10000000 : ℝ) ≤ Real.cos ((209 / 4 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 52 1 4 (209 / 4) (6122167 / 10000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5200_le : Real.cos ((52 : ℝ) * Real.pi / 180) ≤ (3078309 / 5000000 : ℝ) := by
  simpa using cos_hi_sound 52 0 1 52 (3078309 / 5000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5200_ge : (6156609 / 10000000 : ℝ) ≤ Real.cos ((52 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 52 0 1 52 (6156609 / 10000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb52_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5175_le : Real.cos ((207 / 4 : ℝ) * Real.pi / 180) ≤ (1238189 / 2000000 : ℝ) := by
  simpa using cos_hi_sound 51 3 4 (207 / 4) (1238189 / 2000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb51_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5175_ge : (619093 / 1000000 : ℝ) ≤ Real.cos ((207 / 4 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 51 3 4 (207 / 4) (619093 / 1000000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb51_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos51625_le : Real.cos ((413 / 8 : ℝ) * Real.pi / 180) ≤ (3104031 / 5000000 : ℝ) := by
  simpa using cos_hi_sound 51 5 8 (413 / 8) (3104031 / 5000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb51_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos51625_ge : (124161 / 200000 : ℝ) ≤ Real.cos ((413 / 8 : ℝ) * Real.pi / 180) := by
  simpa using cos_lo_sound 51 5 8 (413 / 8) (124161 / 200000) (by norm_num)
    (by dsimp only [cosLoOK]; rw [tb51_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

theorem cos5150_le : Real.cos ((103 / 2 : ℝ) * Real.pi / 180) ≤ (6225151 / 10000000 : ℝ) := by
  simpa using cos_hi_sound 51 1 2 (103 / 2) (6225151 / 10000000) (by norm_num)
    (by dsimp only [cosHiOK]; rw [tb51_eq]; dsimp only [Thomson.AngleCert.SC]; norm_num)

end Thomson.Cap3
