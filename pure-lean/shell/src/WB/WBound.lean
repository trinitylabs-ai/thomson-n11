import WReal
namespace Wide
open PCode Box725 Anchor725
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000

theorem widthValid {s : I} {x : ℝ} (hw : widths s = true)
    (hx : s.l ≤ x*262144 ∧ x*262144 ≤ s.h) : WDen.valid x := by
  rw [widths,decide_eq_true_eq] at hw
  have a : (-2251:ℝ)*262144 ≤ 10000*(s.l:ℝ) := by exact_mod_cast hw.1
  have b : 1000*(s.h:ℝ) ≤ 567*262144 := by exact_mod_cast hw.2
  constructor <;> linarith [hx.1,hx.2]

theorem evBox {i j k x y z a b c : ℝ} {A B C X Y Z : E}
    {p r e L : Nat} {fee : Int} {ch up : Bool}
    (hc : onbox p ch up fee X Y Z A B C r e L = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (ha : ev i j k A = a) (hb : ev i j k B = b) (hc0 : ev i j k C = c)
    (hx : ev i j k X = 262144*x*a) (hy : ev i j k Y = 262144*y*b)
    (hz : ev i j k Z = 262144*z*c)
    (vx : WDen.valid x) (vy : WDen.valid y)
    (hf : L = 0 ∨ 0 ≤ geo x y z) (bd : bounds r e = true) :
    result ch up x y z (quart p x y z) ((fee:ℝ)/10000000) := by
  have hd := evalDen ha hb hc0
  have hp := evalPack p ha hb hc0 hx hy hz
  unfold onbox at hc
  refine evModel hc hi hj hk (u:=262144*a) (v:=262144*b) (w:=262144*c)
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

def Goal (a : Anchor725.A) (s : PFrame.Domain) (L : Nat) :=
  ∀ x y z : ℝ, s.has x y z → (L=0 ∨ 0 ≤ geo x y z) →
    result (a.mode == 2) (a.mode == 1) x y z (quart a.poly x y z) ((a.fee:ℝ)/10000000)
theorem sound {a : Anchor725.A} {s : PFrame.Domain} {f : Box725.B} {r e L : Nat}
    (h : check a s f r e L = true) : Goal a s L := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,wx⟩,wy⟩,_⟩,bd⟩,hc⟩ := h
  intro x y z hs hf
  have u := PFrame.within h1 hs.1
  have v := PFrame.within h2 hs.2.1
  have w := PFrame.within h3 hs.2.2
  have hi := param_nonneg u.1 u.2
  have hj := param_nonneg v.1 v.2
  have hk := param_nonneg w.1 w.2
  refine evBox hc hi hj hk (a:=1 + param f.x x) (b:=1 + param f.y y)
    (c:=1 + param f.z z) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ (widthValid wx u) (widthValid wy v) hf bd
  · simp [one,ev]
  · simp [one,ev]
  · simp [one,ev]
  · exact lin_ok _ _ _ rfl u.2
  · exact lin_ok _ _ _ rfl v.2
  · exact lin_ok _ _ _ rfl w.2
end
end Wide
#print axioms Wide.sound
