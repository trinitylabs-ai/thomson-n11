import FacePriceMVT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-! Mean value bound for signed angle mixtures, retaining cancellation between angles. -/
namespace Thomson.Graph18.FaceMVT
noncomputable section
open Real Set

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {A B C U V W h m x y z x₀ y₀ z₀ : ℝ}
variable {X Y Z : ℝ → ℝ} {t dx dy dz : ℝ}

private theorem dyroot (hy : HasDerivAt Y dy t) (hy' : 0 < 1 - Y t ^ 2) :
    HasDerivAt (fun s => √(1-Y s^2)) (-(Y t * dy)/√(1-Y t^2)) t := by
  convert ((hy.fun_pow 2).const_sub 1).sqrt hy'.ne' using 1
  norm_num
  ring

private def da (x y z dx dy dz : ℝ) :=
  -dx / √(gram x y z) + (z-x*y)*dy/((1-y^2)*√(gram x y z))
    + (y-x*z)*dz/((1-z^2)*√(gram x y z))

private theorem cosfactor (x y z : ℝ) (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) :
    1 - ((x-y*z)/(√(1-y^2)*√(1-z^2)))^2 =
    gram x y z / (√(1-y^2)*√(1-z^2))^2 := by
  rw [div_pow,mul_pow,sq_sqrt hy.le,sq_sqrt hz.le]
  rw [sub_div' (mul_pos hy hz).ne']
  unfold gram
  ring

private theorem theta_diff (hx : HasDerivAt X dx t) (hy : HasDerivAt Y dy t)
    (hz : HasDerivAt Z dz t) (hg : Good (X t) (Y t) (Z t)) :
    HasDerivAt (fun s => θ (X s) (Y s) (Z s)) (da (X t) (Y t) (Z t) dx dy dz) t := by
  obtain ⟨_,hy',hz',hG⟩ := hg
  have a := Real.sqrt_pos.mpr hy'
  have b := Real.sqrt_pos.mpr hz'
  have d := mul_pos a b
  have ht := (hx.sub (hy.mul hz)).fun_div ((dyroot hy hy').mul (dyroot hz hz')) d.ne'
  let q := (X t-Y t*Z t)/(√(1-Y t^2)*√(1-Z t^2))
  have fac : 1-q^2 = _ := cosfactor (X t) _ _ hy' hz'
  have hf : 0 < 1-q^2 := fac.symm ▸ div_pos hG (sq_pos_of_pos d)
  have hq1 : q ≠ -1 := by intro h; rw [h] at hf; norm_num at hf
  have hq2 : q ≠ 1 := by intro h; rw [h] at hf; norm_num at hf
  have res := (Real.hasDerivAt_arccos hq1 hq2).comp t ht
  have hsqrt : √(1-q^2) = √(gram (X t) (Y t) (Z t)) / (√(1-Y t^2)*√(1-Z t^2)) := by
    rw [fac, Real.sqrt_div hG.le, Real.sqrt_sq d.le]
  rw [hsqrt] at res
  convert res using 1
  simp only [da, Pi.mul_apply, Pi.sub_apply]
  have gs := Real.sqrt_pos.mpr hG
  field_simp
  simp only [Real.sq_sqrt hy'.le, Real.sq_sqrt hz'.le]
  ring

private theorem shifted_diff (hx : HasDerivAt X dx t) (hy : HasDerivAt Y dy t)
    (hz : HasDerivAt Z dz t) (h : ℝ) :
    HasDerivAt (fun s => shifted h (X s) (Y s) (Z s))
      (2*((Y t-h)*(Z t-h)+(1-h)*(h-X t))*dx +
       2*((X t-h)*(Z t-h)+(1-h)*(h-Y t))*dy +
       2*((X t-h)*(Y t-h)+(1-h)*(h-Z t))*dz) t := by
  have p := ((((hx.const_mul 2).mul hy).mul hz).const_add 1)
  have r := (((p.sub (hx.fun_pow 2)).sub (hy.fun_pow 2)).sub (hz.fun_pow 2)).const_mul (1-h)
  have s := ((((hx.const_sub 1).const_mul (2*h)).mul (hy.const_sub 1)).mul (hz.const_sub 1))
  convert r.sub s using 1
  simp only [Pi.mul_apply]
  ring

private theorem separate (s u a b c : ℝ) (hu : 0 < u) (hs : 0 < s) :
    (-a*u+b+c)/(u*s) = -a/s + b/(u*s) + c/(u*s) := by
  field_simp

private theorem price_diff (hx : HasDerivAt X dx t) (hy : HasDerivAt Y dy t)
    (hz : HasDerivAt Z dz t) (hg : Good (X t) (Y t) (Z t)) :
    HasDerivAt (fun s => rate A B C U V W h m (X s) (Y s) (Z s))
      (slopeX A B C U h m (X t) (Y t) (Z t) * dx +
       slopeX B A C V h m (Y t) (X t) (Z t) * dy +
       slopeX C A B W h m (Z t) (X t) (Y t) * dz) t := by
  have gy : gram (Y t) (X t) (Z t) = gram (X t) (Y t) (Z t) := by unfold gram; ring
  have gz : gram (Z t) (X t) (Y t) = gram (X t) (Y t) (Z t) := by unfold gram; ring
  have ea := (theta_diff hx hy hz hg).const_mul A
  have eb := (theta_diff hy hx hz
    ⟨hg.2.1,hg.1,hg.2.2.1,gy.symm ▸ hg.2.2.2⟩).const_mul B
  have ec := (theta_diff hz hx hy
    ⟨hg.2.2.1,hg.1,hg.2.1,gz.symm ▸ hg.2.2.2⟩).const_mul C
  have hd := (((((ea.add eb).add ec).add (hx.const_mul U)).add
    (hy.const_mul V)).add (hz.const_mul W)).add ((shifted_diff hx hy hz h).const_mul m)
  convert hd using 1
  unfold da slopeX
  rw [gy, gz]
  have gs := Real.sqrt_pos.mpr hg.2.2.2
  rw [separate _ _ _ _ _ hg.1 gs, separate _ _ _ _ _ hg.2.1 gs,
    separate _ _ _ _ _ hg.2.2.1 gs]
  ring

private theorem path_diff (a b t : ℝ) : HasDerivAt (path a b) (b-a) t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a

theorem price_mvt {dX dY dZ : ℝ}
    (hbox : ∀ t ∈ Icc (0:ℝ) 1, Good (path x₀ x t) (path y₀ y t) (path z₀ z t))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, let X := path x₀ x t; let Y := path y₀ y t; let Z := path z₀ z t
      dX ≤ slopeX A B C U h m X Y Z * (x-x₀) ∧
      dY ≤ slopeX B A C V h m Y X Z * (y-y₀) ∧
      dZ ≤ slopeX C A B W h m Z X Y * (z-z₀)) :
    rate A B C U V W h m x₀ y₀ z₀ + dX + dY + dZ ≤ rate A B C U V W h m x y z := by
  let f := fun s => rate A B C U V W h m (path x₀ x s) (path y₀ y s) (path z₀ z s)
  let d := fun s => slopeX A B C U h m (path x₀ x s) (path y₀ y s) (path z₀ z s) * (x-x₀) +
       slopeX B A C V h m (path y₀ y s) (path x₀ x s) (path z₀ z s) * (y-y₀) +
       slopeX C A B W h m (path z₀ z s) (path x₀ x s) (path y₀ y s) * (z-z₀)
  have diff : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (d s) s :=
    fun s hs => price_diff (path_diff _ _ s) (path_diff _ _ s) (path_diff _ _ s) (hbox s hs)
  obtain ⟨t,ht,hder⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => diff s (Ioo_subset_Icc_self hs))
  have hh := hd t (Ioo_subset_Icc_self ht)
  have hi : dX + dY + dZ ≤ d t := add_le_add (add_le_add hh.1 hh.2.1) hh.2.2
  rw [hder] at hi
  have hp (a b : ℝ) : path a b 1 = b := by unfold path; ring
  have hl (a b : ℝ) : path a b 0 = a := by unfold path; ring
  simp only [f,hp,hl,sub_zero,div_one] at hi
  linarith only [hi]

end
end Thomson.Graph18.FaceMVT
#print axioms Thomson.Graph18.FaceMVT.price_mvt
