import Frame731Defs
import Torque731
import Interval731

/-! Integer tests for each closed arc terminal. Arithmetic uses the same
scale as the interval operations. Only the geodesic test is strict. -/
namespace Thomson.R731

/-- Numerator of the cubic chord majorant, with denominator 240 * scale³. -/
private def scalarQ (n : Int) : Int :=
  240*n*scale^2 + 20*n^2*scale + 3*n^3

/-- Test the geodesic threshold m, the displacement lower bound d, and the
linear row at (d,a). The last inequality uses the coefficients of
6960000000000 * scale² * (frF (val d) (val a) - 13.81545). -/
def scalarOK (l h m d a p : Int) : Bool :=
  decide (1000*h ≤ 523*scale ∧ h ≤ m ∧ m ≤ 2*h ∧
    (scalarQ h + scalarQ (m-h)) * 10^30 < 240*scale^3*731624374999993^2 ∧
    (d ≤ m ∨ 50000*(d-l-p)*scale ≤ 1777*l*(4*scale-l)) ∧
    6182737527263*scale^2 - 12469682727700*d*scale + 1152730000000*d^2
       ≤ 2588190000000*a*scale)

theorem frMono {x y a b : ℝ} (hxy : x ≤ y) (hy : y ≤ 3) (hab : a ≤ b) :
    frF y b ≤ frF x a := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 6 - (x+y) by linarith)
  unfold frF
  linarith only [h, hxy, hab]

private theorem scalarTorqueMono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 523/1000) :
    tqTorque x ≤ tqTorque y := by
  have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 4 - (x+y) by linarith)
  unfold tqTorque
  linarith only [h, hxy]

private theorem scalarGeo {h m : Int}
    (hc : (scalarQ h + scalarQ (m-h)) * 10^30 < 240*scale^3*731624374999993^2) :
    (val h + (val h)^2/12 + (val h)^3/80) +
    ((val m-val h) + (val m-val h)^2/12 + (val m-val h)^3/80) <
    ((1170599/1600000:ℝ)-7/10^15)^2 := by
  unfold scalarQ at hc
  have he := (Int.cast_lt (R := ℝ)).mpr hc
  norm_num [scale, val] at he ⊢
  linarith only [he]

private theorem scalarTorque {d l p : Int}
    (hc : 50000*(d-l-p)*scale ≤ 1777*l*(4*scale-l)) :
    val d ≤ tqTorque (val l) + val p := by
  have he := (Int.cast_le (R := ℝ)).mpr hc
  norm_num [scale, val, tqTorque] at he ⊢
  linarith only [he]

private theorem scalarPrice {d a : Int}
    (hc : 6182737527263*scale^2 - 12469682727700*d*scale + 1152730000000*d^2
       ≤ 2588190000000*a*scale) :
    frF (val d) (val a) ≤ 13.81545 := by
  have he := (Int.cast_le (R := ℝ)).mpr hc
  norm_num [scale, val, frF] at he ⊢
  linarith only [he]

theorem scalarOK_sound {l h m d a p : Int} {x y η z : ℝ}
    (ok : scalarOK l h m d a p = true) (ht : val l ≤ x) (ht' : x ≤ val h)
    (hd : y ≤ 3) (ha : val a ≤ η) (hp : val p ≤ z) (htq : tqTorque x + z ≤ y)
    (hgeo : ∀ u w : ℝ, x ≤ u → u ≤ 523/1000 → u ≤ w → w ≤ 2*u →
      (u+u^2/12+u^3/80)+((w-u)+(w-u)^2/12+(w-u)^3/80) <
      ((1170599/1600000:ℝ)-7/10^15)^2 → w ≤ y) :
    frF y η ≤ 13.81545 := by
  unfold scalarOK at ok
  obtain ⟨hh, hm, hm', hg, he, hf⟩ := of_decide_eq_true ok
  have hhi : val h ≤ 523/1000 := by
    have hu := (Int.cast_le (R := ℝ)).mpr hh
    norm_num [scale, val] at hu ⊢
    linarith only [hu]
  have hlo : val d ≤ y := by
    rcases he with hdm | hdt
    · apply (val_mono hdm).trans
      apply hgeo _ _ ht' hhi (val_mono hm) _ (scalarGeo hg)
      rw [two_mul, ← val_add, ← two_mul]
      exact val_mono hm'
    · exact (scalarTorque hdt).trans
        ((add_le_add (scalarTorqueMono ht (ht'.trans hhi)) hp).trans htq)
  exact (frMono hlo hd ha).trans (scalarPrice hf)

end Thomson.R731
#print axioms Thomson.R731.frMono
#print axioms Thomson.R731.scalarOK_sound
