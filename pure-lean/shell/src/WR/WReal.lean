import WWeight
import WAnalytic
import PBound
namespace Wide
open PCode Box725 Anchor725
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {i j k x y z a b c u v w t d m h N g : ℝ}
variable {T D0 M H N0 G A B C X Y Z U0 V0 W : E}
theorem evSign (up : Bool) (eq : ev i j k A = a*b) :
    ev i j k (signE up A) = WTrig.sgn up a*b := by
  cases up <;> simp [signE,WTrig.sgn,cn,ev,eq]
theorem evSide (ch : Bool) (hu : ev i j k U0 = u) (hx : ev i j k X = x*u) :
    ev i j k (side ch X U0) = WDen.side ch x * u^2 := by
  cases ch <;> simp [side,WDen.side,sq,cn,ev_sub,ev,hu,hx] <;> ring
theorem evGap {XY : E} (ha : ev i j k A = a)
    (hx : ev i j k X = x*a) (hy : ev i j k Y = y*a)
    (hz : ev i j k Z = z*a) (hxy : ev i j k XY = x*y*a) :
    ev i j k (gap A X Y Z XY) = (Anchor725.D:ℝ)*a^2*geo x y z := by
  simp only [gap,geo,cn,sq,ev_sub,ev,hx,hy,hz,hxy,ha]
  norm_num [Anchor725.D]
  <;> ring

theorem evCore (e L : Nat)
    (hd : ev i j k D0 = d) (ht : ev i j k T = t*d)
    (hw : ev i j k W = w) (ha : ev i j k A = u*v*w)
    (hm : ev i j k M = m*(2*u^2*v^2)) (hh : ev i j k H = h*(2*u^2*v^2))
    (hn : ev i j k N0 = N*(u*v*w))
    (hg : ev i j k G = (Anchor725.D:ℝ)*(u*v*w)^2*g) :
    ev i j k (core T D0 M H N0 G A W e L) =
      1000000*(Anchor725.D:ℝ)*w^2*(2*u^2*v^2)^4*d^3*raw m h N t g e L := by
  let f := 2*u^2*v^2
  have nt : ev i j k (tnum T D0) = t*(60-7*t^2)*d^3 := by
    simp only [tnum,ev_sub,cn,sq,ev,hd,ht];norm_num;ring
  have dt : ev i j k (tden T D0) = (60+3*t^2)*d^3 := by
    simp only [tden,ev_sub,cn,sq,ev,hd,ht];norm_num;ring
  have ns : ev i j k (snum M H) = WDen.numerator m h * f^4 := by
    simp only [snum,un,ev_sub,cn,sq,ev,hm,hh,WDen.numerator,f];norm_num;ring
  have ds : ev i j k (sden M H) = WDen.denominator m h * f^3 := by
    simp only [sden,un,ev_sub,cn,sq,ev,hm,hh,WDen.denominator,f];norm_num;ring
  simp only [core,cn,mul3,ev_sub,sq,ev,nt,dt,ns,ds,ha,hm,hw,hn,hg,raw,f,Int.cast_mul,
    Int.cast_natCast]
  norm_num
  <;> ring
theorem evModel {ch up : Bool} {r e L : Nat} {p fee : ℝ}
    (hc : model ch up X Y Z U0 V0 W T D0 r e L = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hu : ev i j k U0 = u) (hv : ev i j k V0 = v) (hw : ev i j k W = w)
    (hhx : ev i j k X = x*u) (hhy : ev i j k Y = y*v) (hhz : ev i j k Z = z*w)
    (hd : ev i j k D0 = d) (ht : ev i j k T = WTrig.tr up p fee*d)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) (pd : 0 < d)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : L = 0 ∨ 0 ≤ geo x y z) (hb : bounds r e = true) : result ch up x y z p fee := by
  simp only [model,checks,Bool.and_eq_true] at hc
  obtain ⟨⟨h0,h1⟩,h2⟩ := hc
  have hl := pay_all h0 i j k hi hj hk
  have hr := pay_all h1 i j k hi hj hk
  have hp := pay_all h2 i j k hi hj hk
  simp only [cn,ev,ev_sub,Int.cast_natCast,hd,ht] at hl hr
  norm_num at hl hr
  apply analytic vx vy hf hb
  · apply le_of_mul_le_mul_right _ pd;linarith only [hl]
  · apply le_of_mul_le_mul_right _ pd;linarith only [hr]
  have ha : ev i j k (mul3 U0 V0 W) = u*v*w := by simp [mul3,ev,hu,hv,hw,mul_assoc]
  have hx : ev i j k (mul3 X V0 W) = x*(u*v*w) := by simp [mul3,ev,hhx,hv,hw,mul_assoc]
  have hy : ev i j k (mul3 Y U0 W) = y*(u*v*w) := by simp only [mul3,ev,hhy,hu,hw];ring
  have hz : ev i j k (mul3 Z U0 V0) = z*(u*v*w) := by simp only [mul3,ev,hhz,hu,hv];ring
  have hxy : ev i j k (mul3 X Y W) = x*y*(u*v*w) := by simp only [mul3,ev,hhx,hhy,hw];ring
  have hn : ev i j k (if ch then sub (.add (mul3 U0 V0 W) (mul3 Z U0 V0))
        (.add (mul3 X V0 W) (mul3 Y U0 W)) else sub (mul3 Z U0 V0) (mul3 X Y W)) =
        WDen.top ch x y z*(u*v*w) := by
    cases ch <;> simp only [WDen.top,Bool.false_eq_true,if_false,if_true,ev_sub,ev,ha,hx,hy,hz,hxy] <;> ring
  let a0 := E.mul (side ch X U0) (sq V0)
  let b0 := E.mul (side ch Y V0) (sq U0)
  have hm : ev i j k (.add a0 b0) = WDen.m ch x y*(2*u^2*v^2) := by
    simp only [a0,b0,ev,sq,evSide ch hu hhx,evSide ch hv hhy,hu,hv,WDen.m];ring
  have hh : ev i j k (sub a0 b0) = WDen.h ch x y*(2*u^2*v^2) := by
    simp only [a0,b0,ev_sub,ev,sq,evSide ch hu hhx,evSide ch hv hhy,hu,hv,WDen.h];ring
  rw [evCore e L hd ht hw ha hm hh (evSign up hn) (evGap ha hx hy hz hxy)] at hp
  exact nonneg_of_mul_nonneg_right hp (by unfold Anchor725.D;norm_num;positivity)
end
end Wide
#print axioms Wide.evModel
