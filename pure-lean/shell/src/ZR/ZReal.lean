import WBound
import XReal
import ZCode
import XSplit
namespace Z725
open PCode Box725 Anchor725 Wide
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {i j k x y z a b c u v w t d m h N g : ℝ}
variable {T D0 M H N0 G A B C X Y Z U0 V0 W : E}

theorem release {e L : Nat} {s : Data}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hl : 0 < L) (hg : 0 ≤ ev i j k G) (hs : 0 ≤ ev i j k (sden M H))
    (hp : 0 ≤ ev i j k (sub (cn L (core T D0 M H N0 G A W e 0))
        (.mul G (feeTerm M H T D0 s)))) :
    0 ≤ ev i j k (core T D0 M H N0 G A W e 0) := by
  have ht := X725.term_nn s hi hj hk
  have hh : 0 ≤ ev i j k (feeTerm M H T D0 s) := by
    simp only [feeTerm,cn,ev]
    norm_num [q]
    positivity
  rw [ev_sub] at hp
  have hq := (mul_nonneg hg hh).trans (sub_nonneg.mp hp)
  simp only [cn,ev,Int.cast_natCast] at hq
  exact nonneg_of_mul_nonneg_right hq (by exact_mod_cast hl)

theorem evModel {ch up : Bool} {r e L : Nat} {p fee : ℝ}
    {s0 : Data} (hL : 0 < L) (hc : Z725.model ch up X Y Z U0 V0 W T D0 r e L s0 = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hu : ev i j k U0 = u) (hv : ev i j k V0 = v) (hw : ev i j k W = w)
    (hhx : ev i j k X = x*u) (hhy : ev i j k Y = y*v) (hhz : ev i j k Z = z*w)
    (hd : ev i j k D0 = d) (ht : ev i j k T = WTrig.tr up p fee*d)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) (pd : 0 < d)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : 0 ≤ geo x y z) (hb : bounds r e = true) : result ch up x y z p fee := by
  simp only [Z725.model,Z725.checks,Bool.and_eq_true] at hc
  obtain ⟨⟨h0,h1⟩,h2⟩ := hc
  have hl := pay_all h0 i j k hi hj hk
  have hr := pay_all h1 i j k hi hj hk
  have hp := pay_all h2 i j k hi hj hk
  simp only [cn,ev,ev_sub,Int.cast_natCast,hd,ht] at hl hr
  norm_num at hl hr
  apply analytic (L:=0) vx vy (.inl rfl) hb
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
  let a0 := E.mul (side ch X U0) (Wide.sq V0)
  let b0 := E.mul (side ch Y V0) (Wide.sq U0)
  have hm : ev i j k (.add a0 b0) = WDen.m ch x y*(2*u^2*v^2) := by
    simp only [a0,b0,ev,Wide.sq,evSide ch hu hhx,evSide ch hv hhy,hu,hv,WDen.m];ring
  have hh : ev i j k (sub a0 b0) = WDen.h ch x y*(2*u^2*v^2) := by
    simp only [a0,b0,ev_sub,ev,Wide.sq,evSide ch hu hhx,evSide ch hv hhy,hu,hv,WDen.h];ring
  have hg := evGap ha hx hy hz hxy
  have hg0 : 0 ≤ ev i j k (gap (mul3 U0 V0 W) (mul3 X V0 W) (mul3 Y U0 W)
      (mul3 Z U0 V0) (mul3 X Y W)) := by
    rw [hg]
    have : 0 < (Anchor725.D:ℝ) := by norm_num [Anchor725.D]
    positivity
  have hs : 0 ≤ ev i j k (sden (.add a0 b0) (sub a0 b0)) := by
    have eq : ev i j k (sden (.add a0 b0) (sub a0 b0)) =
        WDen.denominator (WDen.m ch x y) (WDen.h ch x y)*(2*u^2*v^2)^3 := by
      generalize ht0 : E.add a0 b0 = aa at hm ⊢
      generalize ht1 : sub a0 b0 = bb at hh ⊢
      simp only [sden,un,ev_sub,cn,Wide.sq,ev,hm,hh,WDen.denominator];norm_num;ring
    rw [eq]
    exact mul_nonneg (WDen.given ch vx vy).2.1.le (by positivity)
  have pr := release hi hj hk hL hg0 hs hp
  rw [evCore e 0 hd ht hw ha hm hh (evSign up hn) hg] at pr
  exact nonneg_of_mul_nonneg_right pr (by unfold Anchor725.D;norm_num;positivity)

theorem evBox {i j k x y z a b c : ℝ} {A B C X Y Z : E}
    {p r e L : Nat} {fee : Int} {ch up : Bool}
    {s0 : Data} (hL : 0 < L) (hc : Z725.onbox p ch up fee X Y Z A B C r e L s0 = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ha : ev i j k A = a) (hb : ev i j k B = b) (hc0 : ev i j k C = c)
    (hx : ev i j k X = 262144*x*a) (hy : ev i j k Y = 262144*y*b)
    (hz : ev i j k Z = 262144*z*c)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : 0 ≤ geo x y z) (bd : bounds r e = true) :
    result ch up x y z (quart p x y z) ((fee:ℝ)/10000000) := by
  have hd := evalDen ha hb hc0
  have hp := evalPack p ha hb hc0 hx hy hz
  unfold Z725.onbox at hc
  refine Z725.evModel hL hc hi hj hk (u:=262144*a) (v:=262144*b) (w:=262144*c)
    (d:=10000000*(262144^8*(a*b*c)^4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by positivity) (by positivity) (by positivity) (by positivity) vx vy hf bd
  · norm_num [cn,ev,ha,q]
  · norm_num [cn,ev,hb,q]
  · norm_num [cn,ev,hc0,q]
  · rw [hx];ring
  · rw [hy];ring
  · rw [hz];ring
  · norm_num [cn,ev,hd]
  · cases up <;> simp only [signE,WTrig.tr,WTrig.sgn,Bool.false_eq_true,if_false,if_true,
      ev_sub,cn,ev,hd,hp] <;> norm_num <;> ring

theorem sound {a : Anchor725.A} {s : PFrame.Domain} {f : Box725.B} {r e L : Nat}
    {s0 : Data} (h : Z725.check a s f r e L s0 = true) : Wide.Goal a s 1 := by
  simp only [Z725.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hL,h1⟩,h2⟩,h3⟩,wx⟩,wy⟩,_⟩,bd⟩,hc⟩ := h
  intro x y z hs hf
  have u := PFrame.within h1 hs.1
  have v := PFrame.within h2 hs.2.1
  have w := PFrame.within h3 hs.2.2
  have hi := param_nonneg u.1 u.2
  have hj := param_nonneg v.1 v.2
  have hk := param_nonneg w.1 w.2
  refine Z725.evBox hL hc hi hj hk (a:=1 + param f.x x) (b:=1 + param f.y y)
    (c:=1 + param f.z z) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ (widthValid wx u) (widthValid wy v) (hf.resolve_left (by decide)) bd
  · simp [one,ev]
  · simp [one,ev]
  · simp [one,ev]
  · exact lin_ok _ _ _ rfl u.2
  · exact lin_ok _ _ _ rfl v.2
  · exact lin_ok _ _ _ rfl w.2
end
end Z725
#print axioms Z725.sound
