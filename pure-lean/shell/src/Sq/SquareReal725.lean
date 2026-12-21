import RReal
import SquareCode725
namespace Square725
open Refined725
open Sine725
open PCode Box725 Anchor725 Wide
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {i j k x y z a b c u v w t d m h N g : ℝ}
variable {T D0 M H N0 G A B C X Y Z U0 V0 W : E}



theorem gram_ok (r : ℕ) (xs : List (List Atom)) : 0 ≤ ev i j k (gram r xs) := by
  induction xs with
  | nil => simp [gram,ev]
  | cons f xs ih =>
    simp only [gram,ev,Wide.sq]
    exact add_nonneg (mul_self_nonneg _) ih

theorem relief {e L : Nat} {s : Hint}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hl : 0 < L) (hg : 0 ≤ ev i j k G) (hs : 0 ≤ ev i j k (rd M H))
    (hm : 0 ≤ ev i j k M) (hd : 0 ≤ ev i j k D0)
    (hp : 0 ≤ ev i j k (shifted (sub (E.mul (factor L s) (rp T D0 M H N0 G A W e))
        (debit M H T D0 G W s)) s)) :
    0 ≤ ev i j k (rp T D0 M H N0 G A W e) := by
  have hh : 0 ≤ ev i j k (debit M H T D0 G W s) := by
    have hx := gram_ok (i:=i) (j:=j) (k:=k) s.1 s.2.1
    have hy := gram_ok (i:=i) (j:=j) (k:=k) s.1 s.2.2
    simp only [debit,mul3,cn,ev,tden,Wide.sq,← pow_two]
    norm_num [Anchor725.D,Sine725.K]
    positivity
  have hf : 0 < ev i j k (factor L s) := by
    simp only [factor,cn,ev,High725.lift,ev_pow,one,Int.cast_one]
    positivity
  have hu {F : E} (h : 0 ≤ ev i j k (shifted F s)) : 0 ≤ ev i j k F := by
    simp only [shifted,High725.lift,ev,ev_pow,one,Int.cast_one] at h
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left h (by positivity)) (by positivity)) (by positivity)
  have hr := hu hp
  rw [ev_sub] at hr
  have hq := hh.trans (sub_nonneg.mp hr)
  rw [ev] at hq
  exact nonneg_of_mul_nonneg_right hq hf
theorem evModel {ch up : Bool} {r e L : Nat} {p fee : ℝ}
    {s0 : Hint} (hL : 0 < L) (hc : Square725.model ch up X Y Z U0 V0 W T D0 r e L s0 = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hu : ev i j k U0 = u) (hv : ev i j k V0 = v) (hw : ev i j k W = w)
    (hhx : ev i j k X = x*u) (hhy : ev i j k Y = y*v) (hhz : ev i j k Z = z*w)
    (hd : ev i j k D0 = d) (ht : ev i j k T = WTrig.tr up p fee*d)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) (pd : 0 < d)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : 0 ≤ geo x y z) (hb : Sine725.accepted r e = true) : result ch up x y z p fee := by
  simp only [Square725.model,Square725.checks,Bool.and_eq_true] at hc
  obtain ⟨⟨h0,h1⟩,h2⟩ := hc
  have hl := pay_all h0 i j k hi hj hk
  have hr := pay_all h1 i j k hi hj hk
  have hp := High725.Level3.pay_all h2 i j k hi hj hk
  simp only [cn,ev,ev_sub,Int.cast_natCast,hd,ht] at hl hr
  norm_num at hl hr
  apply Refined725.analytic (L:=0) vx vy (.inl rfl) hb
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
  have hs : 0 ≤ ev i j k (rd (.add a0 b0) (sub a0 b0)) := by
    have eq : ev i j k (rd (.add a0 b0) (sub a0 b0)) =
        RDen.denominator (WDen.m ch x y) (WDen.h ch x y)*(2*u^2*v^2)^3 := by
      generalize ht0 : E.add a0 b0 = aa at hm ⊢
      generalize ht1 : sub a0 b0 = bb at hh ⊢
      simp only [rd,rq,ev_sub,cn,Wide.sq,ev,hm,hh,RDen.denominator, RDen.aux];norm_num;ring
    rw [eq]
    exact mul_nonneg (RDen.given ch vx vy).2.1.le (by positivity)
  have mp : 0 ≤ ev i j k (.add a0 b0) := by
    rw [hm]
    have hh0 := (RDen.given ch vx vy).1
    positivity
  have dp : 0 ≤ ev i j k D0 := hd.symm ▸ pd.le
  have pr := Square725.relief hi hj hk hL hg0 hs mp dp hp
  rw [Refined725.evPay e hd ht hw ha hm hh (evSign up hn) hg] at pr
  have hcore := nonneg_of_mul_nonneg_left pr (by norm_num [Sine725.K])
  exact nonneg_of_mul_nonneg_right hcore (by unfold Anchor725.D;norm_num;positivity)

theorem evBox {i j k x y z a b c : ℝ} {A B C X Y Z : E}
    {p r e L : Nat} {fee : Int} {ch up : Bool}
    {s0 : Hint} (hL : 0 < L) (hc : Square725.onbox p ch up fee X Y Z A B C r e L s0 = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ha : ev i j k A = a) (hb : ev i j k B = b) (hc0 : ev i j k C = c)
    (hx : ev i j k X = 262144*x*a) (hy : ev i j k Y = 262144*y*b)
    (hz : ev i j k Z = 262144*z*c)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : 0 ≤ geo x y z) (bd : Sine725.accepted r e = true) :
    result ch up x y z (quart p x y z) ((fee:ℝ)/10000000) := by
  have hd := evalDen ha hb hc0
  have hp := evalPack p ha hb hc0 hx hy hz
  unfold Square725.onbox at hc
  refine Square725.evModel hL hc hi hj hk (u:=262144*a) (v:=262144*b) (w:=262144*c)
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
    {s0 : Hint} (h : Square725.check a s f r e L s0 = true) : Wide.Goal a s 1 := by
  simp only [Square725.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hL,h1⟩,h2⟩,h3⟩,wx⟩,wy⟩,_⟩,bd⟩,hc⟩ := h
  intro x y z hs hf
  have u := PFrame.within h1 hs.1
  have v := PFrame.within h2 hs.2.1
  have w := PFrame.within h3 hs.2.2
  have hi := param_nonneg u.1 u.2
  have hj := param_nonneg v.1 v.2
  have hk := param_nonneg w.1 w.2
  refine Square725.evBox hL hc hi hj hk (a:=1 + param f.x x) (b:=1 + param f.y y)
    (c:=1 + param f.z z) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ (widthValid wx u) (widthValid wy v) (hf.resolve_left (by decide)) bd
  · simp [one,ev]
  · simp [one,ev]
  · simp [one,ev]
  · exact lin_ok _ _ _ rfl u.2
  · exact lin_ok _ _ _ rfl v.2
  · exact lin_ok _ _ _ rfl w.2
end
end Square725
#print axioms Square725.sound
