import AngleCube725
import AllAnchor725

/- The interior seed is part of the angular bound, not the bound on
   the continuum. Its value is given in units of 10^7 * 2^144. -/
namespace Thomson.Graph18.Joined.Envelope725
open Anchor725 Real
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
set_option Elab.async true

theorem upper_match (k : ℕ) (a : ℕ) : up k a = Fine.AngInt.upper k a := by
  induction a with
  | zero => rfl
  | succ j ih =>
    rw [up,Fine.AngInt.upper,ih]
    rfl
theorem good_match (i d : ℤ) (k : ℕ) : good i d k = Fine.aok i d d k := by
  unfold good high Fine.aok Fine.cosHi
  rw [upper_match]

def coord (x : ℤ) : ℝ := (x:ℝ) / 262144
def alpha0 (a : A) : ℝ := ang (top (a.mode == 2) (coord a.x) (coord a.y) (coord a.z))
    (bottom (a.mode == 2) (coord a.x) (coord a.y))
def val0 (a : A) : ℝ := ((evalQ a.poly a.x a.y a.z : ℤ) : ℝ) / 2^144
def allowance (a : A) : ℝ := (a.fee:ℝ) / 10000000
def difference (a : A) : ℝ :=
  allowance a + if a.mode = 1 then val0 a - alpha0 a else alpha0 a - val0 a
def amount (a : A) : ℝ := (credit a : ℝ) / (10000000 * 2^144)

theorem centre_num (a : A) :
    (n a : ℝ) / 2^36 = top (a.mode == 2) (coord a.x) (coord a.y) (coord a.z) := by
  by_cases h : a.mode = 2 <;> simp [top,coord,n,q,h] <;> ring
theorem centre_den (a : A) :
    (v a : ℝ) / 2^72 = bottom (a.mode == 2) (coord a.x) (coord a.y) := by
  by_cases h : a.mode = 2 <;> simp [bottom,coord,v,q,h] <;> ring

theorem centre_angle (a : A) (ha : 0 < v a)
    (ok : good (sn a * 2^108) (v a * 2^216) a.k = true) :
    (if a.mode = 1 then alpha0 a else π - alpha0 a) ≤ (a.k:ℝ)/262144 := by
  rw [good_match] at ok
  have hv : (0:ℝ) < v a := by exact_mod_cast ha
  have d : 0 < (v a:ℝ)/2^72 := by positivity
  have num : (((sn a * 2^108 : ℤ) : ℝ)) = (sn a:ℝ) / 2^36 * (2^72)^2 := by
    push_cast
    ring
  have den : (((v a * 2^216 : ℤ) : ℝ)) = (√((v a:ℝ)/2^72))^2 * (2^72)^4 := by
    rw [Real.sq_sqrt d.le]
    push_cast
    ring
  have h := Fine.aok_sound ok (Real.sqrt_pos.mpr d) num.le den.le den.ge
  unfold alpha0 ang
  rw [←centre_num,←centre_den]
  by_cases m : a.mode = 1
  · rw [if_pos m]
    simpa only [sn,if_pos m] using h
  · rw [if_neg m]
    simpa only [sn,if_neg m,Int.cast_neg,neg_div,Real.arccos_neg] using h

theorem centre_paid (a : A) (h : check a = true) :
    0 < amount a ∧ amount a ≤ difference a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,_,hv,hc⟩,hangle⟩ := h
  constructor
  · have hh : (0:ℝ) < credit a := by exact_mod_cast hc
    exact div_pos hh (by positivity)
  · have ht := centre_angle a hv hangle
    by_cases m : a.mode = 1
    · rw [if_pos m] at ht
      simp only [difference,amount,val0,allowance,credit,Anchor725.U,Anchor725.D,if_pos m]
      push_cast
      linarith only [ht]
    · rw [if_neg m] at ht
      simp only [difference,amount,val0,allowance,credit,Anchor725.U,Anchor725.D,if_neg m]
      push_cast
      linarith only [ht,Real.pi_gt_d6]

end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.centre_paid



namespace Thomson.Graph18.Joined.Envelope725
open Anchor725 Real
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
set_option Elab.async true

def quartic (p : ℕ) (x y z : ℝ) : ℝ :=
  (((coef p 0:ℤ):ℝ) / 2^72) +
  (((coef p 1:ℤ):ℝ) / 2^72 * z) +
  (((coef p 2:ℤ):ℝ) / 2^72 * z^2) +
  (((coef p 3:ℤ):ℝ) / 2^72 * z^3) +
  (((coef p 4:ℤ):ℝ) / 2^72 * z^4) +
  (((coef p 5:ℤ):ℝ) / 2^72 * y) +
  (((coef p 6:ℤ):ℝ) / 2^72 * y * z) +
  (((coef p 7:ℤ):ℝ) / 2^72 * y * z^2) +
  (((coef p 8:ℤ):ℝ) / 2^72 * y * z^3) +
  (((coef p 9:ℤ):ℝ) / 2^72 * y^2) +
  (((coef p 10:ℤ):ℝ) / 2^72 * y^2 * z) +
  (((coef p 11:ℤ):ℝ) / 2^72 * y^2 * z^2) +
  (((coef p 12:ℤ):ℝ) / 2^72 * y^3) +
  (((coef p 13:ℤ):ℝ) / 2^72 * y^3 * z) +
  (((coef p 14:ℤ):ℝ) / 2^72 * y^4) +
  (((coef p 15:ℤ):ℝ) / 2^72 * x) +
  (((coef p 16:ℤ):ℝ) / 2^72 * x * z) +
  (((coef p 17:ℤ):ℝ) / 2^72 * x * z^2) +
  (((coef p 18:ℤ):ℝ) / 2^72 * x * z^3) +
  (((coef p 19:ℤ):ℝ) / 2^72 * x * y) +
  (((coef p 20:ℤ):ℝ) / 2^72 * x * y * z) +
  (((coef p 21:ℤ):ℝ) / 2^72 * x * y * z^2) +
  (((coef p 22:ℤ):ℝ) / 2^72 * x * y^2) +
  (((coef p 23:ℤ):ℝ) / 2^72 * x * y^2 * z) +
  (((coef p 24:ℤ):ℝ) / 2^72 * x * y^3) +
  (((coef p 25:ℤ):ℝ) / 2^72 * x^2) +
  (((coef p 26:ℤ):ℝ) / 2^72 * x^2 * z) +
  (((coef p 27:ℤ):ℝ) / 2^72 * x^2 * z^2) +
  (((coef p 28:ℤ):ℝ) / 2^72 * x^2 * y) +
  (((coef p 29:ℤ):ℝ) / 2^72 * x^2 * y * z) +
  (((coef p 30:ℤ):ℝ) / 2^72 * x^2 * y^2) +
  (((coef p 31:ℤ):ℝ) / 2^72 * x^3) +
  (((coef p 32:ℤ):ℝ) / 2^72 * x^3 * z) +
  (((coef p 33:ℤ):ℝ) / 2^72 * x^3 * y) +
  (((coef p 34:ℤ):ℝ) / 2^72 * x^4)

theorem quartic0 (a : A) :
    quartic a.poly (coord a.x) (coord a.y) (coord a.z) = val0 a := by
  unfold quartic coord val0 evalQ Anchor725.q
  push_cast
  ring

def Delta (a : A) (x y z : ℝ) : ℝ :=
  let th := ang (top (a.mode == 2) x y z) (bottom (a.mode == 2) x y)
  let P := quartic a.poly x y z
  allowance a + if a.mode = 1 then P - th else th - P

theorem at_origin (a : A) :
    Delta a (coord a.x) (coord a.y) (coord a.z) = difference a := by
  simp only [Delta,quartic0,difference,alpha0]

theorem every_anchor {i : ℕ} (hi : i < 4624) :
    ∃ a ∈ allRows, a.id = i ∧ 0 < amount a ∧
      amount a ≤ Delta a (coord a.x) (coord a.y) (coord a.z) := by
  obtain ⟨a,ha,idx,h⟩ := selected hi
  exact ⟨a,ha,idx,by rw [at_origin];exact centre_paid a h⟩

end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.every_anchor
