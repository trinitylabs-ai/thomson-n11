import SideMid

namespace Thomson.Frame33.SideMid
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.PackedShell.Stencil
open KL Domain
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000

def arcs37 : Bin := ⟨156527051470226373116690246,266983620213216746046180773,437677898240516718115093267⟩

theorem angles37 :
    let c := cosine (pick 37)
    let s := sine (pick 37)
    16117588 ≤ c*12032382+s*11629023 ∧ c*12032382+s*11629023 ≤ 16117589 ∧
    4498415 ≤ s*12032382-c*11629023 ∧ s*12032382-c*11629023 ≤ 4498417 := by
  have hp : verified (pick 37) arcs37 := by decide +kernel
  obtain ⟨⟨lc,hc⟩,⟨ls,hs⟩,_⟩ := angleBound (valid_pick 37) hp
  norm_num only [arcs37,Thomson.PackedShell.Stencil.scale,Int.cast_pow,Int.cast_ofNat] at lc hc ls hs
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lc,hc,ls,hs]

def quad (y : Fin 4 → ℝ) : ℝ :=
  1550118 - (11629023*y 0 - 1209381*y 1 + 4498416*y 2 - 1209381*y 3)
    + 7458341*((y 0)^2+(y 1)^2) + 8633467*((y 2)^2+(y 3)^2)

theorem chartSum (c s a b p q t u : ℝ) (hc : s^2 = 1-c^2)
    (h1 : a^2 + b^2 + p^2 = 1) (h2 : q^2+t^2+u^2 = 1)
    (hcap : c*a*q + s*(b*q + a*t) + (p*u-c*b*t) ≤ (5668513/10000000 + 4/10^12)) :
    (a+c*q+s*t)^2 + (b+s*q-c*t)^2 + (p+u)^2 ≤ 2+2*((5668513/10000000 + 4/10^12):ℝ) := by
  linarith only [hcap,h1,h2,congrArg (fun w => w*(q^2+t^2)) hc]

theorem chartSupport (a b c p q t k : ℝ)
    (hm : a^2+b^2+c^2 ≤ 2+2*((5668513/10000000 + 4/10^12):ℝ))
    (hk : (9479127:ℝ)^2*(2+2*((5668513/10000000 + 4/10^12):ℝ)) + p^2+q^2+t^2 ≤
          2*(9479127:ℝ)*k) : p*a+q*b+t*c ≤ k := by
  linarith only [hm,hk,sq_nonneg (9479127*a-p),sq_nonneg (9479127*b-q),sq_nonneg (9479127*c-t)]
theorem chartProjected {c s x y z w : ℝ} (hcs : s^2 = 1-c^2)
    (hl : 16117588 ≤ c*12032382+s*11629023) (hu : c*12032382+s*11629023 ≤ 16117589)
    (hst : 4498415 ≤ s*12032382-c*11629023) (ht : s*12032382-c*11629023 ≤ 4498417)
    (hv : x^2+y^2 ≤ (74/100:ℝ)^2) (hw : z^2+w^2 ≤ (74/100:ℝ)^2)
    (hcap : let a := Real.sqrt (x^2+y^2)
            let b := Real.sqrt (z^2+w^2)
            c*Real.cos a*Real.cos b + s*(x*Real.sinc a*Real.cos b+z*Real.cos a*Real.sinc b)
            + (y*w-c*x*z)*Real.sinc a*Real.sinc b ≤ (5668513/10000000 + 4/10^12)) :
    600 ≤ 1550118 - (11629023*x - 1209381*y + 4498416*z - 1209381*w)
      + 7458341*(x^2+y^2)+8633467*(z^2+w^2) := by
  let a := Real.sqrt (x^2+y^2)
  let b := Real.sqrt (z^2+w^2)
  let h := c*12032382+s*11629023
  let t := s*12032382-c*11629023
  change 4498415 ≤ t at hst
  change t ≤ 4498417 at ht
  have nt : t^2 ≤ (4498417:ℝ)^2 := pow_le_pow_left₀ (by linarith only [hst]) ht 2
  have u := local_bound 11629023 (-1209381) x y 12032382 7458341 8652900
    (by norm_num) (by norm_num) hv (by norm_num) (by norm_num)
  have v := local_bound t (-1209381) z w h 8633467 3448034
    (by unfold h; linarith only [hl]) (by norm_num) hw (by linarith only [nt])
    (by unfold h; linarith only [hu])
  have n := chartSum c s (Real.cos a) (x*Real.sinc a) (y*Real.sinc a) (Real.cos b)
    (z*Real.sinc b) (w*Real.sinc b) hcs (norm_row x y) (norm_row z w) (by
      dsimp only at hcap
      unfold a b
      linarith only [hcap])
  have m := chartSupport _ _ _ 12032382 11629023 (-1209381) 29699478 n (by norm_num)
  have lz : (4498416-t)*z ≤ 1 := by
    have hz : z^2 ≤ 1 := by linarith only [hw,sq_nonneg w]
    have hm : (4498416-t)^2 ≤ 1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr ht)]
    linarith only [hm,hz,sq_nonneg (4498416-t-z)]
  unfold a b at m
  unfold h t at v
  unfold t at lz
  linarith only [m,u,v,hl,lz]

theorem chartBound (y : Fin 4 → ℝ)
    (hv : ∑ i, (y i)^2 ≤ (74/100:ℝ)^2)
    (hc : pairDot (pick 37) y ≤ (5668513/10000000 + 4/10^12)) : 600 ≤ quad y := by
  obtain ⟨hl,hu,ht,hw⟩ := angles37
  rw [Fin.sum_univ_four] at hv
  apply chartProjected (sine_sq (valid_pick 37)) hl hu ht hw _ _ hc
  · linarith only [hv,sq_nonneg (y 2),sq_nonneg (y 3)]
  · linarith only [hv,sq_nonneg (y 0),sq_nonneg (y 1)]

end
end Thomson.Frame33.SideMid
#print axioms Thomson.Frame33.SideMid.angles37
#print axioms Thomson.Frame33.SideMid.chartProjected
#print axioms Thomson.Frame33.SideMid.chartBound
