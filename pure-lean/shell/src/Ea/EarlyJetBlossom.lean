import EarlyJetSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max

/-! A single secant charge in Bernstein coordinates. The target is the
ordinary energy numerator, so a constant loss is paid once over the broad
annulus. No radial subdivision or assumptions on the direction. -/
namespace Thomson.EarlyJet.Blossom
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def normalized (c : Series) (r : ℝ) : ℝ :=
  c 2 + r*c 3 + r^2*c 4 + r^3*c 5 + r^4*c 6

def polar (c : Series) (x y z t : ℝ) : ℝ :=
  c 2 + (x+y+z+t)/4*c 3 +
    (x*y+x*z+x*t+y*z+y*t+z*t)/6*c 4 +
    (x*y*z+x*y*t+x*z*t+y*z*t)/4*c 5 + x*y*z*t*c 6

def control (c : Series) (a b : ℝ) (i : Fin 5) : ℝ :=
  polar c (if i.val < 4 then a else b) (if i.val < 3 then a else b)
    (if i.val < 2 then a else b) (if i.val < 1 then a else b)

def fee (a b D : ℝ) (i : Fin 5) : ℝ :=
  D * ((4 - (i.val:ℝ))/4 * (1/a^2) + (i.val:ℝ)/4 * (1/b^2))

def blend (t : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  (1-t)^4*v 0 + 4*t*(1-t)^3*v 1 + 6*t^2*(1-t)^2*v 2 +
    4*t^3*(1-t)*v 3 + t^4*v 4

theorem lower {v : Fin 5 → ℝ} {t z : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1)
    (hv : ∀ i, z ≤ v i) : z ≤ blend t v := by
  have hm := sub_nonneg.mpr hh
  rw [show z = blend t (fun _ => z) by unfold blend; ring]
  unfold blend
  gcongr
  all_goals exact hv _

theorem repr (c : Series) (a b t : ℝ) :
    blend t (control c a b) = normalized c ((1-t)*a+t*b) := by
  norm_num [blend,control,polar,normalized]
  ring

theorem repr_fee (a b D t : ℝ) :
    blend t (fee a b D) = D * ((1-t) * (1/a^2) + t * (1/b^2)) := by
  norm_num [blend,fee]
  ring

theorem secant {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 ≤ ((1-t)*a+t*b)^2 * ((1-t)*(1/a^2)+t*(1/b^2)) := by
  have hm := sub_nonneg.mpr hu
  have h : 1 ≤ ((1-t)*a+t*b) * ((1-t)*(1/a)+t*(1/b)) := by
    have he : ((1-t)*a+t*b) * ((1-t)*(1/a)+t*(1/b)) =
        1 + t*(1-t)*(a-b)^2/(a*b) := by field_simp;ring
    rw [he]
    simpa using le_add_of_nonneg_right
      (show 0 ≤ t*(1-t)*(a-b)^2/(a*b) by positivity) (a := (1:ℝ))
  have hs : ((1-t)*(1/a)+t*(1/b))^2 ≤ (1-t)*(1/a^2)+t*(1/b^2) := by
    have he : (1-t)*(1/a^2)+t*(1/b^2) =
        ((1-t)*(1/a)+t*(1/b))^2 + t*(1-t)*(1/a-1/b)^2 := by ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hd := pow_le_pow_left₀ (by norm_num) h 2
  rw [one_pow,mul_pow] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))

theorem radial {c : Series} {a b D m : ℝ} (ha : 0 < a) (hab : a < b) (hD : 0 ≤ D)
    (hp : ∀ i, m + fee a b D i ≤ control c a b i)
    {r : ℝ} (hr : a ≤ r) (hu : r ≤ b) :
    m * r^2 + D ≤ r^2 * normalized c r := by
  have hd := sub_pos.mpr hab
  let t := (r-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hh : t ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  have hx : (1-t)*a+t*b = r := by unfold t;field_simp;ring
  have hm : m ≤ blend t (fun i => control c a b i - fee a b D i) :=
    lower ht hh fun i => le_sub_iff_add_le.mpr (hp i)
  rw [show blend t (fun i => control c a b i - fee a b D i) =
        blend t (control c a b) - blend t (fee a b D) by unfold blend;ring,
      repr,repr_fee,hx] at hm
  have he := secant ha (ha.trans hab) ht hh
  rw [hx] at he
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg r),mul_le_mul_of_nonneg_left he hD]

theorem positive {c : Series} {a b D : ℝ} (ha : 0 < a) (hab : a < b) (hD : 0 ≤ D)
    (hp : ∀ i, fee a b D i < control c a b i)
    {r : ℝ} (hr : a ≤ r) (hu : r ≤ b) :
    D < r^2 * normalized c r := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => control c a b i - fee a b D i) Finset.univ_nonempty
  have hm := radial (m:=control c a b i - fee a b D i) (c:=c) ha hab hD
    (fun j => le_sub_iff_add_le.mp (hi j (Finset.mem_univ _))) hr hu
  exact (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr (hp i)) (sq_pos_of_pos (ha.trans_le hr)))).trans_le hm

end
end Thomson.EarlyJet.Blossom
#print axioms Thomson.EarlyJet.Blossom.radial
#print axioms Thomson.EarlyJet.Blossom.positive
